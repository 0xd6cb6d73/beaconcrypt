-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionBills
/-! The original LiveRespects constructor budget bounds the literal complete stopped Word client, with all permitted nonselected live reveals retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateClient
open RegistrationNativePlatformPublicAdapterLiveFsKemExecution (liveTemplate)
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}
/-- The actual whole stopped Word execution creates at most C private keys under the original public budget. -/
theorem template_creates {I E : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord (E := E) setup checks)
      (liveTemplate (n := n) setup.source budget filter guess target winning created credential publication bounds adversary)).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates (KemSK := KemSK)) budget.create :=
  RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_program_bound setup checks _ _
    (RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills (n := n) setup.source budget filter guess target winning
      created credential publication bounds adversary qRead bounded).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateClient.template_creates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateClient.template_creates

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateClient.template_creates includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreateLow.word_program_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.ledger_creates]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision]
