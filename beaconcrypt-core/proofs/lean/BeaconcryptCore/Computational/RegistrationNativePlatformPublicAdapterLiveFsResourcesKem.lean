-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionExpand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionBills

/-! The exact root and KEM-program components of the public resource certificate. Root calls are bounded by Accept+Finish for every original created server, credential, publication and native state. The original live program creates at most the public creation budget, reveals at most the live-read allowance and never reveals the selected key. These components only repackage the accepted public resource theorems. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsKemExecution (rootClient liveProgram)

variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)

def RootResources (target : Session budget) (winning : Bool) : Prop :=
  ∀ (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (publication : RegistrationNativeExperiment.Public)
    (native : RegistrationNativeKemServerState.State n source × P),
    (rootClient configuration created credential budget filter guess target winning publication bounds adversary native).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot (budget.accept + budget.finish)

def KemResources (qRead : Nat) (target : Session budget) (winning : Bool) : Prop :=
  ∀ (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (publication : RegistrationNativeExperiment.Public),
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) budget.create ∧
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) qRead ∧
    (liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) target.2.val) 0

theorem root_resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    RootResources (n := n) configuration bounds adversary budget filter guess target winning := by
  intro created credential publication native
  exact RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries (n := n)
    configuration created credential budget filter guess target winning publication bounds adversary native qRead (bounded publication)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
theorem kem_resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    KemResources (n := n) (E := E) (setup := setup) (checks := checks) bounds adversary budget filter guess qRead target winning := by
  intro created credential publication
  exact RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_bills
    budget filter guess target winning created credential publication bounds adversary qRead (bounded publication) setup checks

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.RootResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.RootResources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.RootResources excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.KemResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.KemResources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.KemResources excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_bills]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.root_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.root_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.root_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.kem_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.kem_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.kem_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.program_bills]
