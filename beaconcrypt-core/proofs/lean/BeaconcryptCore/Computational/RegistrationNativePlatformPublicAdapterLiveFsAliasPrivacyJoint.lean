-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyTrace

/-! Decision and event comparisons for the same generic CTX probing client.

The joint game keeps the selected key for its key-exclusion test. Its key-free decision is exactly the real source decision of the probing client, while the canonical trace turns a candidate equal to the key into the existing full-output probe event. All comparisons refer to that same constructed client. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds
attribute [local instance] resultMeasurableSpace
variable {R : Type}

local instance resultDiscreteSpace : @DiscreteMeasurableSpace R (resultMeasurableSpace (R := R)) :=
  ⟨fun _ => trivial⟩

local instance jointDiscreteSpace : DiscreteMeasurableSpace (CtxKey × R) := by
  refine ⟨fun s => ?_⟩
  have cover : s = ⋃ key : CtxKey, ({key} ×ˢ ((Prod.mk key) ⁻¹' s)) := by
    ext ⟨key, r⟩
    simp
  rw [cover]
  exact MeasurableSet.iUnion fun key =>
    (MeasurableSet.of_discrete : MeasurableSet ({key} : Set CtxKey)).prod MeasurableSet.of_discrete

/-- The original joint decision marginal equals the exact real source view of the probing client. -/
theorem joint_decision (decode : RawDecoder) (crypto : Pqxdh.Crypto) (run : OracleComp Spec R)
    (cands : R → List CtxKey) (decision : R → Bool) :
    Pr{let z ← joint decode crypto run}[decision z.2 = true] =
      Pr{let b ← Prod.fst <$> sourceGame true decode crypto (probingClient run cands decision)}[b = true] := by
  rw [← prEvent_map (joint decode crypto run) (fun z => decision z.2) (fun b => b = true),
    prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
  apply congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
  simp only [joint, sourceGame, probingClient, map_bind, bind_pure_comp, Functor.map_map,
    simulateQ_map, StateT.run_map]
  apply evalDist_bind_congr
  intro key
  have mapped := congrArg (fun μ : MeasureTheory.Measure R => μ.map decision)
    (probe_marginal (sourceImpl true decode crypto key) initialSource run cands).symm
  simpa only [← evalDist_map_of_discrete, Functor.map_map] using mapped

/-- Every retained canonical key/result pair is reached by the real joint game, by its proved distribution equality. -/
theorem canonical_joint_support (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec R) (cands : R → List CtxKey) (x : CtxKey × (R × ReceiveState))
    (hx : x ∈ support (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
      AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (advR crypto run cands))) :
    (x.1, x.2.1) ∈ support (joint decode crypto run) := by
  apply (mem_support_iff_evalDist_singleton_pos (joint decode crypto run) (x.1, x.2.1)).mpr
  rw [joint_canonical decode crypto run cands]
  apply (mem_support_iff_evalDist_singleton_pos _ _).mp
  rw [support_map]
  exact ⟨x, hx, rfl⟩

/-- The real joint-support count suffices to classify every canonical target-key candidate as the existing probe event. -/
theorem canonical_key_hit (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec R) (cands : R → List CtxKey) (qProbe : Nat)
    (count : ∀ z ∈ support (joint decode crypto run), (cands z.2).length ≤ qProbe)
    (x : CtxKey × (R × ReceiveState))
    (hx : x ∈ support (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
      AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (advR crypto run cands)))
    (hit : x.1 ∈ cands x.2.1) : AdaptiveCtxFullOutputValidation.ProbeEvent qProbe x := by
  obtain ⟨j, hj, hat⟩ := probe_trace decode crypto run cands x hx x.1 hit
  exact probe_hit x.2.2.ctx.publicInputs x.1 j qProbe
    (lt_of_lt_of_le hj (count (x.1, x.2.1) (canonical_joint_support decode crypto run cands x hx))) hat

/-- Any final event of the real joint pair has its exact retained canonical marginal. -/
theorem joint_event (decode : RawDecoder) (crypto : Pqxdh.Crypto) (run : OracleComp Spec R)
    (cands : R → List CtxKey) (event : CtxKey × R → Prop) :
    Pr{let z ← joint decode crypto run}[event z] =
      Pr{let x ← AdaptiveCtxFullOutputValidation.canonicalProjection <$>
        AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (advR crypto run cands)}[
          event (x.1, x.2.1)] := by
  rw [prEvent_eq_evalDist_of_discrete, joint_canonical decode crypto run cands,
    ← prEvent_eq_evalDist_of_discrete, prEvent_map]

/-- The canonical decision without a probe hit is below the original real decision retaining key exclusion. -/
theorem canonical_lower (decode : RawDecoder) (crypto : Pqxdh.Crypto) (run : OracleComp Spec R)
    (cands : R → List CtxKey) (decision : R → Bool) (qProbe : Nat)
    (count : ∀ z ∈ support (joint decode crypto run), (cands z.2).length ≤ qProbe) :
    Pr{let x ← AdaptiveCtxFullOutputValidation.canonicalProjection <$>
      AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto
        (decisionClient crypto (probingClient run cands decision))}[
          x.2.1 = true ∧ ¬ AdaptiveCtxFullOutputValidation.ProbeEvent qProbe x] ≤
      Pr{let z ← joint decode crypto run}[decision z.2 = true ∧ z.1 ∉ cands z.2] := by
  rw [decision_map, canonical_map, prEvent_map, joint_event decode crypto run cands]
  refine prEvent_mono_of_support _ _ _ ?_
  rintro ⟨key, r, state⟩ hx ⟨hdecision, hnoProbe⟩
  exact ⟨hdecision, fun hit => hnoProbe
    (canonical_key_hit decode crypto run cands qProbe count (key, r, state) hx hit)⟩

/-- The key-retaining real decision is below the original key-free real source decision. -/
theorem joint_upper (decode : RawDecoder) (crypto : Pqxdh.Crypto) (run : OracleComp Spec R)
    (cands : R → List CtxKey) (decision : R → Bool) :
    Pr{let z ← joint decode crypto run}[decision z.2 = true ∧ z.1 ∉ cands z.2] ≤
      Pr{let b ← Prod.fst <$> sourceGame true decode crypto (probingClient run cands decision)}[b = true] := by
  rw [← joint_decision decode crypto run cands decision]
  exact prEvent_mono _ _ _ fun _ h => h.1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.resultDiscreteSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.resultDiscreteSpace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.jointDiscreteSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.jointDiscreteSpace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_decision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_joint_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_joint_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_key_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_key_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_lower

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_upper
