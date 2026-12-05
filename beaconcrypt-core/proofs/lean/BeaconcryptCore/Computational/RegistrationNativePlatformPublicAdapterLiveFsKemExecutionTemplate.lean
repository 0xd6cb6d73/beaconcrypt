-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionDecision
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
/-! The actual stopped ledger client is the internal template consumed by the indexed KEM and root hybrids. Captured observations remain private state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
private noncomputable instance instPredicateDecidable {Q : Type} (predicate : Q → Prop) : DecidablePred predicate :=
  fun _ => Classical.propDecidable _

noncomputable def liveTemplate (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) Bool := do
  let result ← (simulateQ (clientLedger crypto.crypto created credential (clientStop created credential target)
    (some target.2.val) publication.serverKeyId bounds) (adversary publication)).run ClientState.initial
  pure (clientDecision crypto budget filter guess target winning (result.1, result.2.ledger) result.2)

/-- The exact client consumed by the hybrid route never asks for the selected reveal. -/
theorem template_selected_quiet (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    (liveTemplate (n := n) crypto budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (fun query => query = .inr target.2.val) 0 := by
  simpa only [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.selected_quiet target.2.val crypto.crypto created credential
      (clientStop created credential target) publication.serverKeyId bounds (adversary publication) (ClientState.initial (n := n))

noncomputable def liveProgram {Index : Type} {base : OracleSpec Index}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RoutedSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks target.1.val)
    (liveTemplate setup.source budget filter guess target winning created credential publication bounds adversary)

/-- The literal compiled program has the required selected-handle zero reveal certificate. -/
theorem program_selected_quiet {Index : Type} {base : OracleSpec Index}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) :
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) target.2.val) 0 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected
  apply IsQueryBoundP.of_imp (p' := fun query => query = .inr target.2.val)
  · intro query counted
    cases query with
    | inl other => exact False.elim counted
    | inr handle => exact congrArg Sum.inr counted
  · exact template_selected_quiet setup.source budget filter guess target winning created credential publication bounds adversary

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_selected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_selected_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_selected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_selected_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveProgram includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_selected_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_selected_quiet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected]
