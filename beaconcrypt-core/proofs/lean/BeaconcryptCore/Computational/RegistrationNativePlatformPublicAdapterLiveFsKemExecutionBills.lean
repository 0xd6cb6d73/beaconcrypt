-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionTemplate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLedgerBills
/-! The actual hybrid template and compiled program obtain their private KEM bounds from the same original public adversary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)
open RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps (Active predicate)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (qRead : Nat)
variable (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))

include bounded in
/-- The actual private template creates and reveals only within the original public budgets. -/
theorem template_bills :
    (liveTemplate (n := n) crypto budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .create) budget.create ∧
    (liveTemplate (n := n) crypto budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK) .reveal) qRead := by
  constructor
  · simpa only [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_creates crypto.crypto created credential
        (clientStop created credential target) (some target.2.val) publication.serverKeyId bounds budget qRead
        (adversary publication) bounded (ClientState.initial (n := n))
  · simpa only [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveals crypto.crypto created credential
        (clientStop created credential target) (some target.2.val) publication.serverKeyId bounds budget qRead
        (adversary publication) bounded (ClientState.initial (n := n))

variable {Index : Type} {base : OracleSpec Index}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)

include bounded in
/-- The exact routed program retains those same private capability allowances through the indexed compiler. -/
theorem program_capabilities :
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) qRead := by
  have bills := template_bills (n := n) setup.source budget filter guess target winning created credential publication bounds adversary qRead bounded
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound setup checks target.1.val .create _ _ bills.1,
    RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound setup checks target.1.val .reveal _ _ bills.2⟩

include bounded in
/-- The exact selection/KEM client has source-derived create/reveal bills and zero selected reveal. -/
theorem program_bills :
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) budget.create ∧
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) qRead ∧
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) target.2.val) 0 := by
  have bills := program_capabilities (n := n) (E := E) budget filter guess target winning created credential publication bounds adversary qRead bounded setup checks
  refine ⟨?_, ?_, program_selected_quiet setup checks budget filter guess target winning created credential publication bounds adversary⟩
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_capabilities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_capabilities

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_bills

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_creates,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_reveals]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_bills includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_capabilities, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_selected_quiet]
