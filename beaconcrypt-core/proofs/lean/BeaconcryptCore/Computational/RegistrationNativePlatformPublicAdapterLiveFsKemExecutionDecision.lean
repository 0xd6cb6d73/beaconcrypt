-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringStart
/-! The executable private client evaluates exactly the original FS event after every initialized stopped run. -/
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
/-- The original session/eligibility/guess decision on the private client witness, with the original sticky stopped-read flag. -/
noncomputable def clientDecision {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State)
    (before : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) : Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord
    (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness crypto budget)
    filter guess winning target value before.snapshots before.history && !before.flag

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


open RegistrationNativePlatformPublicAdapterLiveFsClientLowering (view)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- The actual initialized stopped execution and private client use the same full original FS decision. -/
theorem event_projection (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (returned : packet.val.1.ready = some ready)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) {Value : Type}
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value)
    (result : Value × (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n)
      configuration ready.initial.created ready.initial.credential × Bool))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped
      configuration ready.initial.created ready.initial.credential correct target ready.initial.public.serverKeyId bounds .P) work).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false))) :
    (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision configuration budget filter guess target winning
      ready.initial.created ready.initial.credential ready.initial.public (result.1, result.2.1) && !result.2.2) =
      clientDecision setup.source budget filter guess target winning (result.1, result.2.1.1)
        (view configuration ready.initial.created ready.initial.credential result.2) := by
  have same := RegistrationNativePlatformPublicAdapterLiveFsClientWitness.witness_client configuration objects ensureInit serverEd
    identityIndex identifier rng correct previous packet ready returned bounds budget target work result supported
    (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration ready.initial.created ready.initial.credential result.2.1.2)
  simp only [clientDecision, RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareDecision, view]
  apply congrArg (fun answer => answer && !result.2.2)
  unfold RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord
  apply decide_eq_decide.mpr
  refine exists_congr fun target => and_congr Iff.rfl ?_
  cases winning with
  | false =>
    simp only [Bool.false_eq_true, ite_false, RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt,
      decide_eq_true_iff]
    rw [same]
  | true =>
    simp only [ite_true, RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt, Bool.and_eq_true, decide_eq_true_iff]
    rw [same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.event_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.event_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.event_projection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitness.witness_client]
