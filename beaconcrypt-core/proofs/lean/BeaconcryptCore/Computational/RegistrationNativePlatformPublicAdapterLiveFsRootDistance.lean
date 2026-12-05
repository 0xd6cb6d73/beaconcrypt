-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionRootBound
/-! The original actual session share reaches uniform roots through the same original startup, with the concrete per-branch losses averaged over that sampler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance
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


open RegistrationNativePlatformPublicAdapterLiveFsClientLowering (view)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)



variable {Value : Type}
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)


local notation "startup" => RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng
local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}

noncomputable def rootUniform (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) : ProbComp Bool := do
  let packet ← startup
  match packet.val.1.ready with
  | none => pure false
  | some ready =>
    RegistrationNativePlatformPublicAdapterLiveFsKemExecution.uniformRootAt configuration ready.initial.created ready.initial.credential
      budget filter guess target winning ready.initial.public bounds adversary
      (RegistrationNativeKemServerState.project ready.initial.state, previous)

noncomputable def lossAt (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (packet : Packet) : ENNReal :=
  match packet.val.1.ready with
  | none => 0
  | some ready =>
    RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootLoss configuration ready.initial.created ready.initial.credential
      budget filter guess target winning ready.initial.public bounds adversary
      (RegistrationNativeKemServerState.project ready.initial.state, previous)
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.emptyBook

noncomputable def rootLoss (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) : ENNReal :=
  ∑' packet, Pr{let selected ← startup}[selected = packet] *
    lossAt configuration identityIndex identifier rng bounds adversary budget filter guess previous target winning packet

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
include correct in
/-- The concrete live client reaches uniform roots with its actual KEM/Extract/Expand branch losses averaged over original startup. -/
theorem live_distance (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveGame (n := n) configuration objects ensureInit serverEd
      identityIndex identifier rng bounds adversary budget filter guess previous target winning).boolDistance
      (rootUniform (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target winning)) ≤
      rootLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target winning := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveGame rootUniform rootLoss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro packet _supported
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => simp [lossAt]
  | some ready =>
    dsimp only
    have pool := (RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape setup configuration.generator
      configuration.view previous identityIndex identifier rng (⟨constructor, some ready⟩, world) ready possible rfl).2.1
    have boundedRoot := RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_bound configuration ready.initial.created ready.initial.credential
      budget filter guess target winning ready.initial.public bounds adversary
      (RegistrationNativeKemServerState.project ready.initial.state, previous)
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.emptyBook functional correct qRead (bounded ready.initial.public)
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsClientLowering.initial_side,
      RegistrationNativePlatformPublicAdapterArchivalKemNative.project, pool, lossAt] using boundedRoot

/-- The original actual FS session share reaches the exact uniform-root game with no caller source/client/resource certificate. -/
theorem root_distance (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame (n := n) configuration correct objects ensureInit serverEd
      identityIndex identifier rng bounds adversary budget filter guess previous target winning).boolDistance
      (rootUniform (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target winning)) ≤
      rootLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target winning := by
  have stopped := RegistrationNativePlatformPublicAdapterLiveFsStopLaws.stopped_share (n := n) configuration correct objects ensureInit serverEd
    identityIndex identifier rng bounds adversary filter guess previous target winning
  rw [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.share_client] at stopped
  have actual := live_distance (n := n) configuration objects ensureInit serverEd identityIndex identifier rng correct bounds adversary budget filter guess previous
    functional qRead bounded target winning
  simpa only [ProbComp.boolDistance, ← stopped] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.lossAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.lossAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.live_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.live_distance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.root_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.root_distance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.uniformRootAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.sample]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootLoss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.lossAt, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.rootLoss]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.live_distance includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.root_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.ready_shape]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.root_distance includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.live_distance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.share_client,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopLaws.stopped_share]
