-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionSelection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRootBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared
/-! The concrete original stopped client is the exact prepared correlated-Extract client after the selected KEM hop. -/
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

noncomputable def extractClient : OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client setup checks ambient budget.create target.2 target.1.val native actualTemplate

noncomputable def extractGame : ProbComp Bool := PqxdhCorrelatedExtractFamily.randomGame
  (extractClient configuration created credential budget filter guess target winning publication bounds adversary native)

noncomputable def extractLoss : ENNReal := ENNReal.ofReal (PqxdhCorrelatedExtractFamily.advantage setup.hmac
  (extractClient configuration created credential budget filter guess target winning publication bounds adversary native))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual selected-handle hybrid is the real correlated family game of this same concrete client. -/
theorem kem_family (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    kemHybrid configuration created credential budget filter guess target winning publication bounds adversary native book =ᵈ
      PqxdhCorrelatedExtractFamily.realGame setup.hmac
        (extractClient configuration created credential budget filter guess target winning publication bounds adversary native) := by
  have bills := template_bills (n := n) setup.source budget filter guess target winning created credential publication bounds adversary qRead bounded
  have quiet := template_selected_quiet (n := n) setup.source budget filter guess target winning created credential publication bounds adversary
  have quiet' : (actualTemplate).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive (n := n) (source := source) (KemSK := KemSK) target.2.val) 0 := by
    apply (isQueryBoundP_congr_pred (fun query => ?_)).mp quiet
    cases query <;> simp [RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive]
  simpa only [kemHybrid, RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.hybrid, liveProgram, extractClient] using
    RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_family setup checks ambient budget.create target.2 target.1.val
      native actualTemplate correct book bills.1 quiet'

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original client's Extract hop has exactly the named correlated-family advantage of that concrete client. -/
theorem extract_bound (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((kemHybrid configuration created credential budget filter guess target winning publication bounds adversary native book).boolDistance
      (extractGame configuration created credential budget filter guess target winning publication bounds adversary native)) ≤
      extractLoss configuration created credential budget filter guess target winning publication bounds adversary native := by
  have same := (kem_family configuration created credential budget filter guess target winning publication bounds adversary native book correct qRead bounded).prEvent_eq
    (fun result => result = true)
  simp only [extractGame, extractLoss, PqxdhCorrelatedExtractFamily.advantage, ProbComp.boolDistance,
    ← prEvent_eq_evalDist_singleton, same]
  exact le_rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kem_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kem_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extract_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extract_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extractClient includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kem_family includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_bills, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_selected_quiet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_family]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.extract_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kem_family]
