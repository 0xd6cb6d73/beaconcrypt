-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacyProbe

/-! Exact public-input provenance of the candidate probe suffix.

The dynamic-key reduction forwards each selected public hash query verbatim. In the canonical challenger each such query prepends its exact input, so the final public log starts with the candidate inputs in reverse order. Every candidate therefore has an occurrence inside that prefix, without distinctness or injectivity. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
attribute [local instance] resultMeasurableSpace

/-- The ordinary one-key public hash suffix corresponding to the dynamic selected probes. -/
def publicProbes : List CtxKey → OracleComp ReceiveSpec Unit
  | [] => pure ()
  | c :: cs => do
      let _ ← ReceiveSpec.query (.inl (.inr (.inl ((), probeInput c))))
      publicProbes cs

/-- Reduction-state instrumentation does not alter the exact forwarded candidate requests or their discarded result. -/
theorem reduce_probeAll (crypto : Pqxdh.Crypto) (cs : List CtxKey) (state : ReductionState) :
    Prod.fst <$> (simulateQ (reductionImpl crypto) (probeAll cs)).run state = publicProbes cs := by
  induction cs generalizing state with
  | nil => simp [probeAll, publicProbes]
  | cons c cs ih =>
    simp only [probeAll, publicProbes, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, map_bind]
    simp only [ih]
    simp only [StateT.run, AdaptiveCtxDynamicKnownKeys.reductionImpl, bind_assoc, pure_bind]

/-- The actual result-valued reduction ends in exactly the ordinary candidate-probe suffix. -/
theorem advR_suffix {R : Type} (crypto : Pqxdh.Crypto) (run : OracleComp Spec R)
    (cands : R → List CtxKey) :
    advR crypto run cands = (do
      let z ← AdaptiveCtxDynamicKnownKeys.wrapped crypto run initialReduction
      publicProbes (cands z.1)
      pure z.1) := by
  simp only [advR, AdaptiveCtxDynamicKnownKeys.wrapped, probing, simulateQ_bind,
    StateT.run_bind, map_bind, bind_pure_comp]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  congr 1
  funext z
  simpa only [Functor.map_map] using congrArg (fun program => (fun _ : Unit => z.1) <$> program)
    (reduce_probeAll crypto (cands z.1) z.2)

/-- One actual canonical public probe prepends its exact input, regardless of the hash cache response. -/
theorem public_probe_log (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key c : CtxKey)
    (before : AdaptiveCtxCanonical.CanonicalState) (y : CtxDigest × AdaptiveCtxCanonical.CanonicalState)
    (hy : y ∈ support
      ((AdaptiveCtxCanonical.canonicalImpl decode crypto key (.inl (.inr (.inl ((), probeInput c))))).run before)) :
    y.2.ctx.publicInputs = probeInput c :: before.ctx.publicInputs := by
  simp only [StateT.run, AdaptiveCtxCanonical.canonicalImpl, AdaptiveCtxCanonical.canonicalCtx,
    ctxAdversaryImpl, QueryImpl.add_apply_inl, ctxPublicOracle, bind_pure_comp] at hy
  simp only [Functor.map_map] at hy
  obtain ⟨z, _, rfl⟩ := mem_support_map_peel _ _ hy
  rfl

/-- The whole ordinary probe suffix forms an exact reverse-order prefix of the canonical public log. -/
theorem publicProbes_log (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (cs : List CtxKey) (before : AdaptiveCtxCanonical.CanonicalState) :
    ∀ y ∈ support ((simulateQ (AdaptiveCtxCanonical.canonicalImpl decode crypto key) (publicProbes cs)).run before),
      y.2.ctx.publicInputs = (cs.map probeInput).reverse ++ before.ctx.publicInputs := by
  induction cs generalizing before with
  | nil => simp [publicProbes]
  | cons c cs ih =>
    intro y hy
    simp only [publicProbes, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hy
    obtain ⟨z, hz, hy⟩ := mem_support_bind_peel _ _ hy
    rw [ih z.2 y hy, public_probe_log decode crypto key c before z hz]
    simp [List.reverse_cons, List.append_assoc]

/-- Every full canonical reduction outcome ends with the exact candidate prefix, after its arbitrary original work. -/
theorem advR_log {R : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (run : OracleComp Spec R) (cands : R → List CtxKey) (before : AdaptiveCtxCanonical.CanonicalState)
    (y : R × AdaptiveCtxCanonical.CanonicalState)
    (hy : y ∈ support ((simulateQ (AdaptiveCtxCanonical.canonicalImpl decode crypto key)
      (advR crypto run cands)).run before)) :
    ∃ previous, y.2.ctx.publicInputs = ((cands y.1).map probeInput).reverse ++ previous := by
  rw [advR_suffix] at hy
  simp only [simulateQ_bind, StateT.run_bind, bind_pure_comp] at hy
  simp only [simulateQ_map, StateT.run_map] at hy
  obtain ⟨z, _, hy⟩ := mem_support_bind_peel _ _ hy
  obtain ⟨w, hw, rfl⟩ := mem_support_map_peel _ _ hy
  exact ⟨z.2.ctx.publicInputs, publicProbes_log decode crypto key (cands z.1.1) z.2 w hw⟩

/-- Retaining the key and splitting the canonical cache keeps the complete candidate prefix. -/
theorem retained_probe_prefix {R : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec R) (cands : R → List CtxKey) (x : CtxKey × (R × ReceiveState))
    (hx : x ∈ support (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
      AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (advR crypto run cands))) :
    ∃ previous, x.2.2.ctx.publicInputs = ((cands x.2.1).map probeInput).reverse ++ previous := by
  obtain ⟨z, hz, rfl⟩ := mem_support_map_peel _ _ hx
  simp only [AdaptiveCtxFullOutputValidation.retainedCanonicalGame, bind_pure_comp] at hz
  obtain ⟨key, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨y, hy, rfl⟩ := mem_support_map_peel _ _ hz
  simpa only [AdaptiveCtxFullOutputValidation.canonicalProjection, Prod.map_fst, Prod.map_snd, id_eq,
    AdaptiveCtxCanonical.splitState, CtxIndependentTags.splitHandlerState] using
    (advR_log decode crypto key run cands AdaptiveCtxCanonical.canonicalInitial y hy)

/-- Every candidate has an occurrence inside the exact finite public-probe prefix, including repeated values. -/
theorem prefix_probe_member (cs : List CtxKey) (previous : List Pqxdh.Bytes) (c : CtxKey) (hc : c ∈ cs) :
    ∃ j < cs.length, ((cs.map probeInput).reverse ++ previous)[j]? = some (probeInput c) := by
  have member : probeInput c ∈ (cs.map probeInput).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  obtain ⟨j, hj, hat⟩ := List.mem_iff_getElem.mp member
  refine ⟨j, by simpa only [List.length_reverse, List.length_map] using hj, ?_⟩
  exact (List.getElem?_append_left hj).trans (List.getElem?_eq_some_iff.mpr ⟨hj, hat⟩)

/-- Every candidate of an actual canonical probing outcome appears within its finite candidate-sized public prefix. -/
theorem probe_trace {R : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec R) (cands : R → List CtxKey) (x : CtxKey × (R × ReceiveState))
    (hx : x ∈ support (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
      AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (advR crypto run cands))) :
    ∀ c ∈ cands x.2.1, ∃ j < (cands x.2.1).length, x.2.2.ctx.publicInputs[j]? = some (probeInput c) := by
  intro c hc
  obtain ⟨previous, logged⟩ := retained_probe_prefix decode crypto run cands x hx
  simpa only [logged] using prefix_probe_member (cands x.2.1) previous c hc

/-- An exact target-key input at a counted public index triggers the existing full-output key-probe event. -/
theorem probe_hit (inputs : List Pqxdh.Bytes) (key : CtxKey) (j qProbe : Nat) (hj : j < qProbe)
    (hat : inputs[j]? = some (probeInput key)) :
    CtxNonceAeadIndDollar.CtxKeyProbeHit key (CtxNonceAeadIndDollar.ctxPrefixProbeVector qProbe inputs) := by
  refine ⟨⟨j, hj⟩, ?_⟩
  simp [CtxNonceAeadIndDollar.ctxPrefixProbeVector, hat, CtxNonceAeadIndDollar.prefixCandidate?_eq_some_iff,
    CtxPrefixIsolation.SecretPrefixQuery, probeInput, List.take_of_length_le (le_of_eq key.toList_length)]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.publicProbes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.publicProbes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.reduce_probeAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.reduce_probeAll

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.advR_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.advR_suffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.public_probe_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.public_probe_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.publicProbes_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.publicProbes_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.advR_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.advR_log

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.retained_probe_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.retained_probe_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.prefix_probe_member' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.prefix_probe_member

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_hit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_hit
