-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsKnown
/-! Initial candidate accounting counts actual explicit-transcript read attempts. Ordinary callbacks and challenge bookkeeping preserve the observation list, including refusal and optional replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (tick)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

private theorem low_raw_observations {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (query : Low.Domain) (before : StateG Root source KemSK)
    (result : Low.Range query × StateG Root source KemSK)
    (supported : result ∈ support ((lowG lastOf none query).run before)) :
    result.2.history.observations = before.history.observations := by
  obtain ⟨view, _first, rest⟩ := mem_support_bind_peel _ _ supported
  obtain ⟨returned, _second, final⟩ := mem_support_bind_peel _ _ rest
  have same := eq_of_mem_support_pure _ final
  subst result
  rfl

private theorem low_view_raw_observations {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (query : Low.Domain) (before : StateG Root source KemSK)
    (result : (Low.Range query × View Root) × StateG Root source KemSK)
    (supported : result ∈ support ((lowViewG lastOf none query).run before)) :
    result.2.history.observations = before.history.observations := by
  apply low_raw_observations lastOf query before (result.1.1, result.2)
  rw [← lowG_lowViewG, support_map]
  exact ⟨result, supported, rfl⟩

/-- One initial query adds at most one observation, and only in the explicit live-read branch. -/
theorem initial_query_observations_raw {Root ObsT : Type} (lastOf : ObsT → Option Root)
    (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (before : StateGI Root source KemSK) (result : (Combined).Range query × StateGI Root source KemSK)
    (supported : result ∈ support ((initialG lastOf refused bit query).run before)) :
    result.2.core.history.observations.length ≤ before.core.history.observations.length +
      (if query.isRight = true then 1 else 0) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      obtain ⟨returned, actual, final⟩ := mem_support_bind_peel _ _ supported
      have same := eq_of_mem_support_pure _ final
      subst result
      have frame := low_raw_observations lastOf (.inl ordinary) before.core returned actual
      simpa only [frame, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using (Nat.le_refl before.core.history.observations.length)
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [initialG, StateT.run] at supported
        split at supported
        · obtain ⟨returned, actual, final⟩ := mem_support_bind_peel _ _ supported
          have same := eq_of_mem_support_pure _ final
          subst result
          have frame := low_view_raw_observations lastOf _ before.core returned actual
          simpa only [frame, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using (Nat.le_refl before.core.history.observations.length)
        · have same := eq_of_mem_support_pure _ supported
          subst result
          exact Nat.le_refl _
  | inr request =>
    obtain ⟨returned, actual, final⟩ := mem_support_bind_peel _ _ supported
    have same := eq_of_mem_support_pure _ final
    subst result
    exact readT_observations _ refused request before.core returned actual

/-- Any stateful Word implementation restricts raw replies without increasing observation cost. -/
theorem initial_query_observations {Root ObsT WordState J : Type} {targetSpec : OracleSpec J}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp targetSpec)))
    (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (before : StateGI Root source KemSK × WordState)
    (result : (Combined).Range query × (StateGI Root source KemSK × WordState))
    (supported : result ∈ support ((stack (initialG lastOf refused bit) word query).run before)) :
    result.2.1.core.history.observations.length ≤ before.1.core.history.observations.length +
      (if query.isRight = true then 1 else 0) := by
  rw [stack_apply, support_map] at supported
  obtain ⟨completed, actual, rfl⟩ := supported
  apply initial_query_observations_raw lastOf refused bit query before.1 completed.1
  apply OracleComp.support_simulateQ_run'_subset word _ before.2
  rw [StateT.run'_eq, support_map]
  exact ⟨completed, actual, rfl⟩

/-- The original explicit read-attempt cap bounds the complete adaptive initial history. -/
theorem initial_history_bound {Root ObsT WordState J Value : Type} {targetSpec : OracleSpec J}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp targetSpec)))
    (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (work : OracleComp Combined Value) (qRead : Nat)
    (bounded : work.IsQueryBoundP (fun query => query.isRight = true) qRead)
    (before : StateGI Root source KemSK × WordState)
    (result : Value × (StateGI Root source KemSK × WordState))
    (supported : result ∈ support ((simulateQ (stack (initialG lastOf refused bit) word) work).run before)) :
    result.2.1.core.history.observations.length ≤ before.1.core.history.observations.length + qRead := by
  apply bounded.cost_le_of_mem_support_run_simulateQ (fun state => state.1.core.history.observations.length) _ _ before result supported
  · intro query counted state returned actual
    have step := initial_query_observations word lastOf refused bit query state returned actual
    simpa only [counted, ↓reduceIte] using step
  · intro query notCounted state returned actual
    have step := initial_query_observations word lastOf refused bit query state returned actual
    simpa only [notCounted, ↓reduceIte, Nat.add_zero] using step

private theorem interpreted_support_subset {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec ProbComp) (work : OracleComp spec Value) :
    support (simulateQ impl work) ⊆ support work := by
  have included := support_simulateQ_run'_subset (impl.liftTarget (StateT Unit ProbComp)) work ()
  have same : (simulateQ (impl.liftTarget (StateT Unit ProbComp)) work).run' () = simulateQ impl work := by
    rw [simulateQ_liftTarget, StateT.run'_eq, liftM_run_StateT]
    simp only [map_bind, map_pure, bind_pure]
  rw [same] at included
  exact included

section Client
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {P E I R Value : Type} {base : OracleSpec I} {n : Nat}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Every raw initialized-client result has at most six candidates per permitted read attempt. -/
theorem initial_cands_raw_bound
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit : Bool) (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (qRead : Nat)
    (respects : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary ready.initial.public))
    (point : IPoint n source P KemSK Value)
    (supported : point ∈ support (initialClient cfg rootIndex target bit previous ready adversary)) :
    (candsI point).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  have bound := initial_history_bound
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
    last (some target.2.val) bit (adversary ready.initial.public) qRead respects.2
    (initialClientGI, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold
      (RegistrationNativeKemServerState.project ready.initial.state, previous)) point supported
  have candidates := RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length [] point.2.1.core.history
  simp only [initialClientGI, List.length_nil, Nat.zero_add] at bound
  simp only [List.length_nil, Nat.zero_add] at candidates
  simpa only [candsI, List.length_map, RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand,
    List.length_nil, Nat.zero_add] using candidates.trans (Nat.mul_le_mul_left 6 bound)

/-- The original chosen-world cell simulation preserves the same read-attempt candidate bound. -/
theorem initial_cands_bound
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (bit : Bool) (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (qRead : Nat)
    (respects : RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects budget qRead (adversary ready.initial.public))
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (point : IPoint n source P KemSK Value)
    (supported : point ∈ support (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      (initialClient cfg rootIndex target bit previous ready adversary))) :
    (candsI point).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  exact initial_cands_raw_bound cfg rootIndex target bit previous ready adversary qRead respects point
    (interpreted_support_subset _ _ supported)

end Client

#guard_full_output_values initial_history_bound includes [initial_query_observations]
#guard_full_output_values initial_cands_raw_bound includes [initial_history_bound, RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length]
#guard_full_output_values initial_cands_bound includes [initial_cands_raw_bound]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_query_observations_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_query_observations_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_query_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_query_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_history_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_cands_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_cands_raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_cands_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.initial_cands_bound
