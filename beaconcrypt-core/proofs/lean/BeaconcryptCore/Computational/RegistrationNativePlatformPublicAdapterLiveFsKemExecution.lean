-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionClient
/-! The actual startup-bound stopped FS game is the same concrete routed private client, including constructor refusal. -/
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

noncomputable def liveGame (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) : ProbComp Bool := do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match returned : packet.val.1.ready with
  | none => pure false
  | some ready =>
    liveReal configuration ready.initial.created ready.initial.credential budget filter guess target winning ready.initial.public bounds adversary
      (RegistrationNativePlatformPublicAdapterLiveFsClientLowering.sideOf configuration ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial configuration objects ensureInit serverEd
          identityIndex identifier rng previous packet ready returned, false)).1

/-- The original initialized stopped share is exactly this concrete private KEM client, with its literal startup and refusal branch. -/
theorem share_client (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) :
    RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedShare (n := n) configuration correct objects ensureInit serverEd
      identityIndex identifier rng bounds adversary filter guess previous target winning =
    liveGame (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous target winning := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedShare
    RegistrationNativePlatformPublicAdapterLiveFsStop.stoppedProfile liveGame
  simp only [StateT.run, map_bind]
  apply bind_congr
  intro packet
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, possible⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    simp only [Functor.map_map]
    exact stopped_real configuration objects ensureInit serverEd identityIndex identifier rng correct previous _ ready rfl
      bounds budget target filter guess winning adversary

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.share_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.share_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveGame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.liveReal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical.sample]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.share_client includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecution.stopped_real]
