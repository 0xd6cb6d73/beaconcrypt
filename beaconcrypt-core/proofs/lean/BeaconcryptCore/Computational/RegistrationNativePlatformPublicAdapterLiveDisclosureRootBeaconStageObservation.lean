-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageCarrier
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The same actual source callback and actual privately collected pending Beacon callback have identical Stage trees. Their existing structural joint sampler consequently identifies the source birth descriptor with its root-aware annotation without changing the old source coupling. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem pure_apply {T X : Type} {m : Type → Type} [Monad m] (value : X) (before : T) :
    (pure value : StateT T m X) before = pure (value, before) := rfl

private theorem modify_apply {T : Type} {m : Type → Type} [Monad m] (function : T → T) (before : T) :
    (modify function : StateT T m Unit) before = pure ((), function before) := rfl

open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential


local notation "Client" => RegistrationNativeKemServerState.State n source
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Collected" => RootState × Trace

local notation "Log" => RegistrationNativePlatformPublicAdapterSourceTrace.Stage


open RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource (stages)

/-- Both actual complete active callback trees agree on every first-record Stage; the current source object is derived from the maintained carrier internally. -/
theorem active (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (index : Nat) (input : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : before.1.1.1.1.1.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime) :
    (fun result => stages result.2.2) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential (.inl (.inr (.finish index input)))).run before.1 =
      (fun result => result.2.2) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation
          (.inl (.inr (.finish index input)))).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before,
              stages before.1.2) := by
  obtain ⟨self, prekey, actualOneTime, kem, found, stored⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageCarrier.active setup configuration.view configuration.views created credential
      before.1.1.1.1 before.1.1.2.base index owner pending oneTime selected phase
  have sourceStage := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStagePhysicalSource.active_callback configuration created credential
    self pending prekey actualOneTime kem stored input owner oneTime before.1.1.1.1.1 index selected phase before.1.1.1.1.2
      before.1.1.2 found before.1.1.1.2 before.1.2
  exact sourceStage.trans (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.finish configuration created credential correct
    index input before owner pending oneTime selected phase (stages before.1.2)).symm

attribute [local irreducible] RegistrationNativePlatformPublicAdapterLoggedJoint.handler
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low

/-- The existing joined source/root sampler equates the actual source Stage descriptor and reached annotation at every active supported leaf, without resampling or a caller log-equivalence premise. -/
theorem sample (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (index : Nat) (input : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : before.1.1.1.1.1.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime)
    (packet : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.Packet (n := n) configuration created credential
      (.inl (.inr (.finish index input))))
    (supported : packet ∈ support (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample configuration created credential correct
      (.inl (.inr (.finish index input))) (before, stages before.1.2))) :
    stages packet.val.1.2.2 = packet.val.2.2.2 := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinRefinement.refined
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.leftObservation configuration created credential)
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.rightObservation _ _
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.common configuration created credential correct
      (.inl (.inr (.finish index input))) (before, stages before.1.2))
    (fun result => stages result.2.2) (fun result => result.2.2)
    (active configuration created credential correct index input before owner pending oneTime selected phase) packet supported

/-- Every supported earlier active joined callback retains its identical complete after-state while exposing a reached annotation equal to the actual source Stage tape. -/
theorem query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (index : Nat) (input : Slice U8)
    (before after : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (reply : Option Pqxdh.Bytes)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before))
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : before.1.1.1.1.1.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime) :
    ∃ later, stages after.1.2 = later ∧
      (reply, (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after, later)) ∈ support
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation
          (.inl (.inr (.finish index input)))).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before,
              stages before.1.2)) := by
  obtain ⟨later, lifted⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_lift configuration created credential correct
    (.inl (.inr (.finish index input))) before after (stages before.1.2) reply supported
  have sampled := lifted
  change (reply, (after, later)) ∈ support
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.update configuration created credential
      (.inl (.inr (.finish index input))) <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample configuration created credential correct
          (.inl (.inr (.finish index input))) (before, stages before.1.2)) at sampled
  rw [support_map] at sampled
  obtain ⟨packet, called, same⟩ := sampled
  have matched := sample configuration created credential correct index input before owner pending oneTime selected phase packet called
  have logs := congrArg (fun result => stages result.2.1.1.2) same
  change stages packet.val.1.2.2 = stages after.1.2 at logs
  have tapes := congrArg (fun result => result.2.2) same
  change packet.val.2.2.2 = later at tapes
  refine ⟨later, logs.symm.trans (matched.trans tapes), ?_⟩
  exact (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_support configuration created credential correct
    (.inl (.inr (.finish index input))) (before, stages before.1.2) (after, later) reply lifted).2

/-- Every actual successful old joined Finish derives its own pending phase and retains the identical after-state with the reached annotation equal to its actual source Stage tape. -/
theorem success (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (index : Nat) (input : Slice U8)
    (before after : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (application : Pqxdh.Bytes)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    ∃ later, stages after.1.2 = later ∧
      (some application, (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after, later)) ∈ support
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation
          (.inl (.inr (.finish index input)))).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before,
              stages before.1.2)) := by
  obtain ⟨later, lifted⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_lift configuration created credential correct
    (.inl (.inr (.finish index input))) before after (stages before.1.2) (some application) supported
  have paired := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_support configuration created credential correct
    (.inl (.inr (.finish index input))) (before, stages before.1.2) (after, later) (some application) lifted).2
  obtain ⟨owner, pending, oneTime, selected, phase⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low configuration created credential index input (stages before.1.2) before
      (some application, (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after, later))
        application paired rfl
  exact query configuration created credential correct index input before after (some application) supported owner pending oneTime selected phase

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.sample

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.success
