-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosureCtx
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputValidation
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPublicBounds

/-! Candidate probes for the generic full-output CTX alias comparison.

After the original adaptive run, the analysis hashes every candidate as a public selected CTX input. These requests leave the original result distribution unchanged and retain a concrete prefix of the public input log. No executable handle client or cell service enters this generic construction. -/

open OracleComp OracleSpec ENNReal
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownKeys AdaptiveCtxDynamicKnownBounds

variable {R : Type}

local instance resultMeasurableSpace : MeasurableSpace R := ⊤

/-- The candidate's exact bytes form its public CTX prefix probe. -/
def probeInput (c : CtxKey) : Pqxdh.Bytes := c.toList

/-- Query the selected public CTX hash once per candidate, in list order. -/
def probeAll : List CtxKey → OracleComp Spec Unit
  | [] => pure ()
  | c :: cs => do
      let _ ← Spec.query (.inl (.inl (.inr (.inl ((), probeInput c)))))
      probeAll cs

/-- Preserve the original result while appending all of its candidate probes. -/
def probing (run : OracleComp Spec R) (cands : R → List CtxKey) : OracleComp Spec R := do
  let r ← run
  probeAll (cands r)
  pure r

/-- Apply the original decision after the analysis-only candidate suffix. -/
def probingClient (run : OracleComp Spec R) (cands : R → List CtxKey) (decision : R → Bool) :
    OracleComp Spec Bool := decision <$> probing run cands

/-- The real source game retaining its sampled selected key and its original result. -/
noncomputable def joint (decode : RawDecoder) (crypto : Pqxdh.Crypto) (run : OracleComp Spec R) :
    ProbComp (CtxKey × R) := do
  let key ← $ᵗ CtxKey
  let z ← (simulateQ (sourceImpl true decode crypto key) run).run initialSource
  pure (key, z.1)

/-- The result-valued ordinary one-key adversary of the probed dynamic-key run. -/
noncomputable def advR (crypto : Pqxdh.Crypto) (run : OracleComp Spec R) (cands : R → List CtxKey) :
    OracleComp ReceiveSpec R := Prod.fst <$> wrapped crypto (probing run cands) initialReduction

/-- Discarding the lossless probe suffix preserves the original result distribution for every source interpreter. -/
theorem probe_marginal {σ : Type} (impl : QueryImpl Spec (StateT σ ProbComp)) (s : σ)
    (run : OracleComp Spec R) (cands : R → List CtxKey) :
    𝒟[Prod.fst <$> (simulateQ impl (probing run cands)).run s] =
      𝒟[Prod.fst <$> (simulateQ impl run).run s] := by
  simp only [probing, simulateQ_bind, StateT.run_bind, map_bind, bind_pure_comp]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  conv_rhs => rw [map_eq_bind_pure_comp]
  apply evalDist_bind_congr
  intro x
  simp only [OracleComp.evalDist_map_const, Function.comp_apply, evalDist_pure]

/-- The Boolean one-key client is the original decision mapped over the same result-valued adversary. -/
theorem decision_map (crypto : Pqxdh.Crypto) (run : OracleComp Spec R) (cands : R → List CtxKey)
    (decision : R → Bool) :
    decisionClient crypto (probingClient run cands decision) = decision <$> advR crypto run cands := by
  simp only [decisionClient, probingClient, advR, AdaptiveCtxDynamicKnownKeys.wrapped,
    simulateQ_map, StateT.run_map, Functor.map_map]

/-- Mapping the adversary result preserves the exact retained key and complete projected canonical state. -/
theorem canonical_map {α β : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (f : α → β) (adv : OracleComp ReceiveSpec α) :
    AdaptiveCtxFullOutputValidation.canonicalProjection <$>
        AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (f <$> adv) =
      Prod.map id (Prod.map f id) <$>
        (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
          AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto adv) := by
  simp only [AdaptiveCtxFullOutputValidation.retainedCanonicalGame, AdaptiveCtxCanonical.canonicalGame,
    simulateQ_map, StateT.run_map, map_bind, bind_pure_comp, Functor.map_map]
  rfl

/-- At each fixed key, the original dynamic-key result is the result of its exact canonical one-key interpretation. -/
theorem real_result (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (run : OracleComp Spec R) :
    Prod.fst <$> (simulateQ (sourceImpl true decode crypto key) run).run initialSource =
      Prod.fst <$> AdaptiveCtxCanonical.canonicalGame decode crypto key
        (Prod.fst <$> AdaptiveCtxDynamicKnownKeys.wrapped crypto run initialReduction) := by
  trans Prod.fst <$>
    (simulateQ (AdaptiveCtxSharedModes.targetImpl true decode crypto key)
      (Prod.fst <$> AdaptiveCtxDynamicKnownKeys.wrapped crypto run initialReduction)).run
        AdaptiveCtxSharedModes.initialState
  · have exactRun := congrArg (fun computation => Prod.fst <$> computation)
      (schedule_interpretation true decode crypto key run initialReduction AdaptiveCtxSharedModes.initialState)
    simpa only [simulateQ_map, StateT.run_map, Functor.map_map, erase, initialSource] using exactRun.symm
  · have canonicalRun := congrArg (fun computation => Prod.fst <$> computation)
      (AdaptiveCtxSharedModes.real_schedule decode crypto key
        (Prod.fst <$> AdaptiveCtxDynamicKnownKeys.wrapped crypto run initialReduction)
        AdaptiveCtxSharedModes.initialState)
    simpa only [Functor.map_map, Prod.map_fst, id_eq, AdaptiveCtxSharedModes.canonical_initial,
      AdaptiveCtxCanonical.canonicalGame] using canonicalRun

/-- The real joint key/result law is the corresponding marginal of the full canonical game of the probing adversary. -/
theorem joint_canonical (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (run : OracleComp Spec R) (cands : R → List CtxKey) :
    𝒟[joint decode crypto run] =
      𝒟[(fun x => (x.1, x.2.1)) <$>
        (AdaptiveCtxFullOutputValidation.canonicalProjection <$>
          AdaptiveCtxFullOutputValidation.retainedCanonicalGame decode crypto (advR crypto run cands))] := by
  simp only [joint, AdaptiveCtxFullOutputValidation.retainedCanonicalGame,
    map_bind, bind_pure_comp, Functor.map_map]
  apply evalDist_bind_congr
  intro key
  have marginal := probe_marginal (sourceImpl true decode crypto key) initialSource run cands
  rw [real_result decode crypto key (probing run cands)] at marginal
  have mapped := congrArg (fun μ : MeasureTheory.Measure R => μ.map (Prod.mk key)) marginal.symm
  simpa only [← evalDist_map_of_discrete, Functor.map_map, advR,
    AdaptiveCtxFullOutputValidation.canonicalProjection, Prod.map_apply, Prod.map_fst, id_eq] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.resultMeasurableSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.resultMeasurableSpace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeInput' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probeAll

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probingClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.advR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.advR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_marginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probe_marginal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.decision_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.decision_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.canonical_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.real_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.real_result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.joint_canonical
