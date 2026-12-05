-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionTemplate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootLedgerBills
/-! The concrete original stopped template obtains its private root-family cap from the original public Accept and Finish budgets. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRule (clientStop)
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}

/-- The actual stopped template makes at most the original Accept+Finish number of private root-family calls. -/
theorem template_roots (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    (liveTemplate (n := n) crypto budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK))
      (budget.accept + budget.finish) := by
  simpa only [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_roots crypto.crypto created credential
      (clientStop created credential target) (some target.2.val) publication.serverKeyId bounds budget qRead
      (adversary publication) bounded (ClientState.initial (n := n))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_roots
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_roots includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.ledger_roots]
