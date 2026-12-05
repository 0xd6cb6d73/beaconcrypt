-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverPrefix
/-! The original initial client internally retains its captured designation transcript prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
variable {n : Nat} {Root ObsT KemSK : Type} {source : RegistrationNativeMldsa.Source}
local notation "GI" => StateGI Root source KemSK
local notation "InitSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
private def capture_prefix (before : GI) : Prop :=
  ∀ held, before.selected = some held → List.IsPrefix held.publicBefore before.transcript

private theorem capture_query (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    (query : (InitSpec).Domain) (before : GI) (actual : (InitSpec).Range query × GI)
    (prior : capture_prefix before)
    (called : actual ∈ support ((initialG lastOf refused bit query).run before)) :
    capture_prefix actual.2 := by
  cases query with
  | inl issued =>
    cases issued with
    | inl ordinary =>
      simp only [initialG, StateT.run, ← map_eq_pure_bind] at called
      obtain ⟨point, _, rfl⟩ := mem_support_map_peel _ _ called
      intro held chosen
      exact (prior held chosen).trans ⟨[RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry.mk (.inl ordinary)
        (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project ordinary point.1)], rfl⟩
    | inr challengeQuery =>
      cases challengeQuery with
      | build session left right =>
        by_cases admitted : !before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
        · simp only [initialG, ite_eq_left admitted, StateT.run, ← map_eq_pure_bind] at called
          obtain ⟨point, _, rfl⟩ := mem_support_map_peel _ _ called
          intro held chosen
          have same := Option.some.inj chosen
          subst held
          exact ⟨[RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right point.1.1], rfl⟩
        · simp only [initialG, ite_eq_right admitted, StateT.run, support_pure, Set.mem_singleton_iff] at called
          rcases called with rfl
          intro held chosen
          exact (prior held chosen).trans
            ⟨[RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none], rfl⟩
  | inr request =>
    simp only [initialG, StateT.run, ← map_eq_pure_bind] at called
    obtain ⟨point, _, rfl⟩ := mem_support_map_peel _ _ called
    exact prior

/-- Arbitrary original initial programs preserve their SAME captured transcript prefix. -/
theorem initial_program_saved_prefix (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (before : GI) (actual : Value × GI)
    (prior : ∀ held, before.selected = some held → List.IsPrefix held.publicBefore before.transcript)
    (called : actual ∈ support ((simulateQ (initialG lastOf refused bit) work).run before)) :
    ∀ held, actual.2.selected = some held → List.IsPrefix held.publicBefore actual.2.transcript := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query (initialG lastOf refused bit) capture_prefix
    (fun query current invariant reached supported => capture_query lastOf refused bit query current reached invariant supported)
    work before prior actual called

/-- The original empty client internally supplies the saved designation-prefix invariant. -/
theorem initial_cold_designation_prefix (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool) {Value : Type}
    (work : OracleComp InitSpec Value) (actual : Value × GI)
    (called : actual ∈ support ((simulateQ (initialG lastOf refused bit) work).run initialClientGI)) :
    ∀ held, actual.2.selected = some held →
      List.IsPrefix (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix actual.2.transcript) := by
  have prior : capture_prefix (Root := Root) (source := source) (KemSK := KemSK) initialClientGI := by
    intro held impossible
    nomatch impossible
  have raw := initial_program_saved_prefix lastOf refused bit work initialClientGI actual prior called
  intro held chosen
  exact initial_designation_prefix held.publicBefore actual.2.transcript (raw held chosen)

open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun)

/-- SAME actual interpreted initial work retains its captured designation prefix after only state projection. -/
theorem initial_interpreted_designation_prefix (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    {Value State : Type} (work : OracleComp InitSpec Value)
    (inner : QueryImpl (VSpec Root ObsT source KemSK) (StateT State (OracleComp RootSpec)))
    (before : State) (actual : (Value × GI) × State)
    (called : actual ∈ support ((simulateQ inner
      ((simulateQ (initialG lastOf refused bit) work).run initialClientGI)).run before)) :
    ∀ held, actual.1.2.selected = some held →
      List.IsPrefix (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix actual.1.2.transcript) := by
  have projected : actual.1 ∈ support ((simulateQ inner
      ((simulateQ (initialG lastOf refused bit) work).run initialClientGI)).run' before) := by
    rw [StateT.run', support_map]
    exact ⟨actual, called, rfl⟩
  have raw := OracleComp.support_simulateQ_run'_subset inner
    ((simulateQ (initialG lastOf refused bit) work).run initialClientGI) before projected
  exact initial_cold_designation_prefix lastOf refused bit work actual.1 raw

/-- The actual full stacked client and underlying state share the SAME saved designation prefix. -/
theorem initial_stacked_designation_prefix (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    {Value State : Type} (work : OracleComp InitSpec Value)
    (inner : QueryImpl (VSpec Root ObsT source KemSK) (StateT State (OracleComp RootSpec)))
    (before : State) (actual : Value × (GI × State))
    (called : actual ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (initialG lastOf refused bit) inner) work).run (initialClientGI, before))) :
    ∀ held, actual.2.1.selected = some held →
      List.IsPrefix (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix actual.2.1.transcript) := by
  have nested : ((actual.1, actual.2.1), actual.2.2) ∈ support ((simulateQ inner
      ((simulateQ (initialG lastOf refused bit) work).run initialClientGI)).run before) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run, support_map]
    exact ⟨actual, called, rfl⟩
  exact initial_interpreted_designation_prefix lastOf refused bit work inner before _ nested

/-- The original stateful uniform run retains that SAME full stacked result's designation prefix. -/
theorem initial_uniform_designation_prefix (lastOf : ObsT → Option Root) (refused : Option Nat) (bit : Bool)
    {Value State : Type} (work : OracleComp InitSpec Value)
    (inner : QueryImpl (VSpec Root ObsT source KemSK) (StateT State (OracleComp RootSpec)))
    (before : State) (actual : Value × (GI × State))
    (called : actual ∈ support (uniformRun ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (initialG lastOf refused bit) inner) work).run (initialClientGI, before)))) :
    ∀ held, actual.2.1.selected = some held →
      List.IsPrefix (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix actual.2.1.transcript) := by
  have raw := OracleComp.support_simulateQ_run'_subset PqxdhCorrelatedExpandHybrid.uniformImpl _ ∅ called
  exact initial_stacked_designation_prefix lastOf refused bit work inner before actual raw


#guard_full_output_values initial_program_saved_prefix includes [capture_query, OracleComp.simulateQ_run_preserves_inv_of_query]
#guard_full_output_values initial_cold_designation_prefix includes [initial_program_saved_prefix, initial_designation_prefix]
#guard_full_output_values initial_interpreted_designation_prefix includes [initial_cold_designation_prefix, OracleComp.support_simulateQ_run'_subset]
#guard_full_output_values initial_stacked_designation_prefix includes [initial_interpreted_designation_prefix, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
#guard_full_output_values initial_uniform_designation_prefix includes [initial_stacked_designation_prefix, OracleComp.support_simulateQ_run'_subset]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_saved_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_program_saved_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_designation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_cold_designation_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_interpreted_designation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_interpreted_designation_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_stacked_designation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_stacked_designation_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_designation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.initial_uniform_designation_prefix
