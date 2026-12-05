-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
/-! Observation length follows from source query bounds for every oracle reply, including none. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem step_length
    (query : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (past : Obs) (result : (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × Obs)
    (supported : result ∈ support ((observeRoot query).run past)) :
    result.2.length ≤ past.length + (if IsRoot query then 1 else 0) := by
  cases query with
  | inl query =>
    simp only [observeRoot, StateT.run, bind_pure_comp, support_map, Set.mem_image] at supported
    obtain ⟨reply, _, same⟩ := supported
    cases same
    simp [IsRoot]
  | inr query =>
    cases query with
    | inl request =>
      simp only [observeRoot, rootQuery, StateT.run, bind_pure_comp, support_map, Set.mem_image] at supported
      obtain ⟨reply, _, same⟩ := supported
      cases same
      by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;> simp [fixed, IsRoot]
    | inr query =>
      simp only [observeRoot, StateT.run, bind_pure_comp, support_map, Set.mem_image] at supported
      obtain ⟨reply, _, same⟩ := supported
      cases same
      simp [IsRoot]

/-- Any root-aware callback with a root-query cap records at most that many optional replies. -/
theorem observation_bound
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (IsRoot (KemSK := KemSK)) cap) (past : Obs) :
    ∀ result ∈ support ((simulateQ observeRoot work).run past), result.2.length ≤ past.length + cap := by
  apply IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (impl := observeRoot) (p := IsRoot (KemSK := KemSK)) List.length
  · intro query counted state result supported
    simpa only [counted, ite_true] using step_length query state result supported
  · intro query uncounted state result supported
    simpa only [uncounted, ite_false, Nat.add_zero] using step_length query state result supported
  · exact bounded

/-- Every possible observation from an actual public Finish contains at most one reply. -/
theorem finish_observation_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (index : Nat) (raw : Slice U8) :
    ∀ result ∈ support ((simulateQ observeRoot
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks
        (.inl (.inr (.finish index raw))))).run []), result.2.length ≤ 1 := by
  simpa using observation_bound _ 1 (low_finish_bound setup checks index raw) []

/-- The observation bound holds under any actual stateful root-service implementation and every supported execution. -/
theorem observation_run_bound {S : Type}
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (IsRoot (KemSK := KemSK)) cap) (past : Obs) (before after : S)
    (result : Value × Obs)
    (supported : (result, after) ∈ support ((simulateQ implementation ((simulateQ observeRoot work).run past)).run before)) :
    result.2.length ≤ past.length + cap := by
  apply observation_bound work cap bounded past result
  apply OracleComp.support_simulateQ_run'_subset implementation _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨(result, after), supported, rfl⟩

/-- Every supported actual public Finish execution records at most one optional root reply. -/
theorem finish_run_observation_bound {S : Type}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (index : Nat) (raw : Slice U8) (before after : S)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl (.inr (.finish index raw))) × Obs)
    (supported : (result, after) ∈ support ((simulateQ implementation ((simulateQ observeRoot
      (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks (.inl (.inr (.finish index raw))))).run [])).run before)) :
    result.2.length ≤ 1 := by
  simpa using observation_run_bound implementation _ 1 (low_finish_bound setup checks index raw) [] before after result supported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.observation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.observation_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.finish_observation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.finish_observation_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.observation_run_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.observation_run_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.finish_run_observation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBoundsObservation.finish_run_observation_bound
