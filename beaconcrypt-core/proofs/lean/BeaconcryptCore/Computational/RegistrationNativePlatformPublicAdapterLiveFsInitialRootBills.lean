-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileTemplate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
/-! The actual initial-payload template derives its private creation, reveal and root-family bills from the original public query budgets. The selected challenge retains its literal Build class on both admission and refusal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
open RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps (Active predicate)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (publicKind LiveRespects)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

private theorem create_step
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (bit : Bool)
    (query : (Combined).Domain) (before : ClientState n source KemSK) :
    ((clientHandler created credential policy refused bit query).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .create)
      (if publicKind (source := source) (KemSK := KemSK) 1 query = true then 1 else 0) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      have charged : RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active .create (.inl ordinary) ↔
          publicKind (source := source) (KemSK := KemSK) 1 (.inl (.inl ordinary)) = true := by
        cases ordinary with
        | inl coin => simp [RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active,
          RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Creates,
          publicKind, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
          RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore,
          RegistrationNativeLedgerCaps.coreKind, PqxdhDeploymentCompileBudget.commandKind,
          PqxdhDeploymentInterface.queryClass]
        | inr command => cases command <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active,
          RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Creates,
          publicKind, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
          RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
          RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
          RegistrationNativeLedgerCaps.coreKind, PqxdhDeploymentCompileBudget.commandKind,
          PqxdhDeploymentInterface.queryClass]
      simpa only [clientHandler, clientOrdinary, StateT.run, bind_pure_comp,
        isQueryBoundP_map_iff, charged] using
        RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_step .create none (.inl ordinary) before.lower
    | inr challenge => cases challenge with
      | build session left right =>
        change ((clientChallenge bit session left right).run before).IsQueryBoundP _ 0
        simp only [clientChallenge, StateT.run]
        split
        · simp [clientSelectedBuild, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
            bind_pure_comp, isQueryBoundP_query_bind_iff, Active,
            RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active,
            RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Creates,
            RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
            RegistrationNativeLedgerCaps.coreKind]
          intro _opening
          change ¬(4 : Fin 12) = 1
          decide
        · exact isQueryBoundP_pure _ _ _
  | inr request =>
    simpa only [clientHandler, clientRead, StateT.run, bind_pure_comp, isQueryBoundP_map_iff,
      publicKind, Bool.false_eq_true, ite_false, reduceCtorEq] using
      RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step created credential .create
        (fun _ opening asked => policy before.transcript opening asked) refused request before.lower

private theorem reveal_step
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (bit : Bool)
    (query : (Combined).Domain) (before : ClientState n source KemSK) :
    ((clientHandler created credential policy refused bit query).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .reveal)
      (if query.isRight = true then 1 else 0) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      simpa only [clientHandler, clientOrdinary, StateT.run, bind_pure_comp, isQueryBoundP_map_iff,
        RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active, reduceCtorEq,
        false_and, ite_false, Sum.isRight_inl, Bool.false_eq_true] using
        RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_step .reveal none (.inl ordinary) before.lower
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [clientHandler, clientChallenge, StateT.run, Sum.isRight_inl, Bool.false_eq_true, ite_false]
        split
        · simp [clientSelectedBuild, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
            bind_pure_comp, isQueryBoundP_query_bind_iff, Active,
            RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active]
        · exact isQueryBoundP_pure _ _ _
  | inr request =>
    simpa only [clientHandler, clientRead, StateT.run, bind_pure_comp, isQueryBoundP_map_iff,
      Sum.isRight_inr, ite_true] using
      RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step created credential .reveal
        (fun _ opening asked => policy before.transcript opening asked) refused request before.lower

private theorem roots_step
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (refused : Option Nat) (bit : Bool)
    (query : (Combined).Domain) (before : ClientState n source KemSK) :
    ((clientHandler created credential policy refused bit query).run before).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK))
      (if publicKind (source := source) (KemSK := KemSK) 3 query = true ∨
          publicKind (source := source) (KemSK := KemSK) 5 query = true then 1 else 0) := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      have charged : RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement (.inl ordinary) ↔
          publicKind (source := source) (KemSK := KemSK) 3 (.inl (.inl ordinary)) = true ∨
          publicKind (source := source) (KemSK := KemSK) 5 (.inl (.inl ordinary)) = true := by
        cases ordinary with
        | inl coin => simp [RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement,
          RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.CoreAgreement,
          publicKind, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
          RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore,
          RegistrationNativeLedgerCaps.coreKind, PqxdhDeploymentCompileBudget.commandKind,
          PqxdhDeploymentInterface.queryClass]
        | inr command => cases command <;> simp [RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement,
          RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.CoreAgreement,
          publicKind, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
          RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
          RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
          RegistrationNativeLedgerCaps.coreKind, PqxdhDeploymentCompileBudget.commandKind,
          PqxdhDeploymentInterface.queryClass]
      simpa only [clientHandler, clientOrdinary, StateT.run, bind_pure_comp, isQueryBoundP_map_iff, charged] using
        RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_step none (.inl ordinary) before.lower
    | inr challenge => cases challenge with
      | build session left right =>
        change ((clientChallenge bit session left right).run before).IsQueryBoundP _ 0
        simp only [clientChallenge, StateT.run]
        split
        · simp [clientSelectedBuild, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
            bind_pure_comp, isQueryBoundP_query_bind_iff,
            RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active,
            RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement,
            RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.CoreAgreement,
            RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
            RegistrationNativeLedgerCaps.coreKind]
          intro _opening
          change ¬(4 : Fin 12) = 3 ∧ ¬(4 : Fin 12) = 5
          decide
        · exact isQueryBoundP_pure _ _ _
  | inr request =>
    simpa only [clientHandler, clientRead, StateT.run, bind_pure_comp, isQueryBoundP_map_iff,
      publicKind, Bool.false_eq_true, or_self, ite_false] using
      RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.read_zero created credential
        (fun _ opening asked => policy before.transcript opening asked) refused request before.lower

/-- The actual per-bit initial template creates and reveals within the original public allowances. -/
theorem template_bills (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) (qRead : Nat) (bounded : LiveRespects budget qRead work) :
    (liveTemplate (n := n) crypto budget target winning guess bit created credential work).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .create) budget.create ∧
    (liveTemplate (n := n) crypto budget target winning guess bit created credential work).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .reveal) qRead := by
  constructor
  · have bound := (bounded.1 1).simulateQ_run_of_step
      (impl := clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit)
      (q := Active (n := n) (source := source) (KemSK := KemSK) .create)
      (fun query charged current => by simpa only [charged, ite_true] using create_step created credential (stopPolicy created credential target) (some target.2.val) bit query current)
      (fun query quiet current => by simpa only [quiet, Bool.false_eq_true, ite_false] using create_step created credential (stopPolicy created credential target) (some target.2.val) bit query current)
      (ClientState.initial (n := n))
    simpa [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff, PqxdhDeploymentInterface.Budget.cap] using bound
  · have bound := bounded.2.simulateQ_run_of_step
      (impl := clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit)
      (q := Active (n := n) (source := source) (KemSK := KemSK) .reveal)
      (fun query charged current => by simpa only [charged, ite_true] using reveal_step created credential (stopPolicy created credential target) (some target.2.val) bit query current)
      (fun query quiet current => by simpa only [quiet, Bool.false_eq_true, ite_false] using reveal_step created credential (stopPolicy created credential target) (some target.2.val) bit query current)
      (ClientState.initial (n := n))
    simpa only [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff] using bound

/-- Only original Accept and Finish allowances pay for root-family queries of the actual initial template. -/
theorem template_roots (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) (qRead : Nat) (bounded : LiveRespects budget qRead work) :
    (liveTemplate (n := n) crypto budget target winning guess bit created credential work).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK))
      (budget.accept + budget.finish) := by
  have original := RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.union_bound work
    (fun query => publicKind (source := source) (KemSK := KemSK) 3 query = true)
    (fun query => publicKind (source := source) (KemSK := KemSK) 5 query = true)
    _ _ (bounded.1 3) (bounded.1 5)
  have bound := original.simulateQ_run_of_step
      (impl := clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit)
      (q := RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK))
    (fun query charged current => by simpa only [charged, ite_true] using roots_step created credential (stopPolicy created credential target) (some target.2.val) bit query current)
    (fun query quiet current => by simpa only [quiet, ite_false] using roots_step created credential (stopPolicy created credential target) (some target.2.val) bit query current)
    (ClientState.initial (n := n))
  simpa [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff, PqxdhDeploymentInterface.Budget.cap] using bound

/-- Indexed compilation retains both capability bills of the same actual initial template. -/
theorem program_capabilities {Index : Type} {base : OracleSpec Index}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) (qRead : Nat) (bounded : LiveRespects budget qRead work) :
    (liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
    (liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) qRead := by
  have bills := template_bills (n := n) setup.source budget target winning guess bit created credential work qRead bounded
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound setup checks target.1.val .create _ _ bills.1,
    RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound setup checks target.1.val .reveal _ _ bills.2⟩

/-- The actual initial program has the original create/reveal bills and no selected-handle reveal. -/
theorem program_bills {Index : Type} {base : OracleSpec Index}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) (qRead : Nat) (bounded : LiveRespects budget qRead work) :
    (liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) budget.create ∧
    (liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) qRead ∧
    (liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) target.2.val) 0 := by
  have bills := program_capabilities (n := n) (E := E) setup checks budget target winning guess bit created credential work qRead bounded
  refine ⟨?_, ?_, program_selected_quiet setup checks budget target winning guess bit created credential work⟩
  · apply (isQueryBoundP_congr_pred (p := predicate .create) ?_).mp bills.1
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [predicate, RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate,
        RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemReservation.IsCreate]
    · rfl
  · apply (isQueryBoundP_congr_pred (p := predicate .reveal) ?_).mp bills.2
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [predicate, RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate,
        RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemPoolSource.IsReveal]
    · rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_capabilities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_capabilities

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_bills

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_bills includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.read_zero]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_bills includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_capabilities,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.program_selected_quiet]
