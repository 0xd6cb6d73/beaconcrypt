-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionExtract
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared
/-! The same concrete stopped template reaches the ordinary uniform-root game at its actual Accept+Finish root-query allowance. -/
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


noncomputable def rootClient : OracleComp PqxdhCorrelatedExpand.RootSpec Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client setup checks ambient budget.create target.2 target.1.val native actualTemplate

noncomputable def uniformRootAt : ProbComp Bool := PqxdhCorrelatedExpandHybrid.uniformGame
  (rootClient configuration created credential budget filter guess target winning publication bounds adversary native)

noncomputable def expandLoss : ENNReal := RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.loss
  setup checks ambient budget.create target.2 target.1.val native actualTemplate (budget.accept + budget.finish)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual prepared root client has the original Accept+Finish cap, derived from the original public adversary. -/
theorem root_client_queries (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    (rootClient configuration created credential budget filter guess target winning publication bounds adversary native).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot (budget.accept + budget.finish) := by
  exact RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots setup checks ambient budget.create target.2 target.1.val
    native actualTemplate _ (template_roots setup.source budget filter guess target winning created credential publication bounds adversary qRead bounded)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual stopped client reaches uniform roots at the existing ordered HMAC Expand loss with its internally derived cap. -/
theorem expand_bound (qRead : Nat)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((extractGame configuration created credential budget filter guess target winning publication bounds adversary native).boolDistance
      (uniformRootAt configuration created credential budget filter guess target winning publication bounds adversary native)) ≤
      expandLoss configuration created credential budget filter guess target winning publication bounds adversary native := by
  simpa only [extractGame, extractClient, uniformRootAt, rootClient, expandLoss] using
    RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.expand_bound setup checks ambient budget.create target.2 target.1.val native actualTemplate
      (budget.accept + budget.finish)
      (template_roots setup.source budget filter guess target winning created credential publication bounds adversary qRead bounded)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.uniformRootAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.uniformRootAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expandLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expandLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expand_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expand_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootClient includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveTemplate,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_client_queries includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_roots]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.expand_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.template_roots,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.expand_bound]
