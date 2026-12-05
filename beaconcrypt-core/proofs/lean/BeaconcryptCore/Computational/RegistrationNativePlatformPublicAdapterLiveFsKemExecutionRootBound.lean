-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionExpand
/-! Concrete ordinary KEM, correlated Extract and ordered HMAC Expand bounds compose for the exact original stopped template. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
private theorem ennreal_distance_triangle (first middle last : ProbComp Bool) :
    ENNReal.ofReal (first.boolDistance last) ≤
      ENNReal.ofReal (first.boolDistance middle) + ENNReal.ofReal (middle.boolDistance last) :=
  (ENNReal.ofReal_le_ofReal (ProbComp.boolDistance_triangle first middle last)).trans ENNReal.ofReal_add_le

variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (recordOwner)

open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessView (viewSnapshot)

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
local notation "Record" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration created credential

open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (afterLow)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide (newObs)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential


local notation "RootState" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "Collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "ambient" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential


variable {Value : Type}
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
variable (publication : RegistrationNativeExperiment.Public) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (native : RegistrationNativeKemServerState.State n source × P)
variable (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
local notation "actualProgram" => liveProgram (n := n) (E := E) setup checks budget filter guess target winning created credential publication bounds adversary
local notation "actualOther" => RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac)


local notation "actualTemplate" => liveTemplate (n := n) setup.source budget filter guess target winning created credential publication bounds adversary



noncomputable def rootLoss : ENNReal :=
  kemLoss configuration created credential budget filter guess target winning publication bounds adversary native book +
  extractLoss configuration created credential budget filter guess target winning publication bounds adversary native +
  expandLoss configuration created credential budget filter guess target winning publication bounds adversary native

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual stopped client reaches the exact uniform-root game at its concrete KEM, Extract and Expand losses, with every client bill derived internally. -/
theorem root_bound (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((liveReal configuration created credential budget filter guess target winning publication bounds adversary
      ((native, PqxdhLiveKemBirth.empty), book)).boolDistance
      (uniformRootAt configuration created credential budget filter guess target winning publication bounds adversary native)) ≤
      rootLoss configuration created credential budget filter guess target winning publication bounds adversary native book := by
  have kemHop := kem_bound configuration created credential budget filter guess target winning publication bounds adversary native book
    functional qRead bounded
  have extractHop := extract_bound configuration created credential budget filter guess target winning publication bounds adversary native book
    correct qRead bounded
  have expandHop := expand_bound configuration created credential budget filter guess target winning publication bounds adversary native qRead bounded
  have remaining := (ennreal_distance_triangle
    (kemHybrid configuration created credential budget filter guess target winning publication bounds adversary native book)
    (extractGame configuration created credential budget filter guess target winning publication bounds adversary native)
    (uniformRootAt configuration created credential budget filter guess target winning publication bounds adversary native)).trans
      (add_le_add extractHop expandHop)
  have combined := (ennreal_distance_triangle
    (liveReal configuration created credential budget filter guess target winning publication bounds adversary
      ((native, PqxdhLiveKemBirth.empty), book))
    (kemHybrid configuration created credential budget filter guess target winning publication bounds adversary native book)
    (uniformRootAt configuration created credential budget filter guess target winning publication bounds adversary native)).trans
      (add_le_add kemHop remaining)
  simpa only [rootLoss, add_assoc] using combined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootLoss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kemLoss, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractLoss, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expandLoss]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kem_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extract_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expand_bound]
