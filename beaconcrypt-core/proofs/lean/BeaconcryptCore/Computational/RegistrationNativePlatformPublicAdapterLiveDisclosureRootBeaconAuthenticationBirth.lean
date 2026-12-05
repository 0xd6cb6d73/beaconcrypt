-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep
/-! The SAME actual joined Beacon Finish pins its installed initializer to its original root occurrence, decoded response and real mandatory ML verification. Source and annotated Stage equality identifies the initializer structurally; no root value selects an authentication occurrence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationBirth
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (RecordedObjects RecordedWorld)
open RegistrationNativePlatformSdkReification (Backend)
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "SourceState" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Log" => RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev State := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential



local notation "Joint" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
local notation "Stage" => RegistrationNativePlatformPublicAdapterSourceTrace.Stage
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (empty)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageSource (stages)

/-- Private source certificate for the literal received response and actual initializer pin. It is not a live getter or a source-security premise. -/
noncomputable def Certificate (input : Slice U8) (initial : registration.BeaconInitialKdf) : Prop :=
  ∃ (packet : registration.ResponsePacket) (request : registration.MldsaVerificationRequest),
    RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) = some packet ∧
    request.public_key = initial.agreement.binding.server_pin.public_key ∧
    request.signature = packet.signature ∧ request.context = authentication.SIGNING_CONTEXT ∧
    RegistrationAuthenticationShared.verifyMldsa source.verify request = true

/-- Every actual successful joined Beacon Finish internally links its exact installed source initializer to the original pre-clear root demand and real private source receipt. -/
theorem built (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (application : Pqxdh.Bytes)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    ∃ (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (agreed : agreement.BeaconAgreement),
      origin.birth = .beacon initial completed ∧
      (scan after.1.2 empty).roots = Function.update (scan before.1.2 empty).roots (.beacon index) (some origin) ∧
      origin.callback = (scan before.1.2 empty).position + 1 ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.Positioned setup.source origin.birth ∧
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      Certificate (source := source) input initial ∧
      Nonempty (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac agreed after.2.2) := by
  obtain ⟨sourceInitial, sourceCompleted, origin, kind, installed, ordinal, sourceStages, positioned⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconBirth.joint configuration created credential correct
      before after index input application supported
  obtain ⟨later, sameStages, rootSupported⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageObservation.success configuration created credential correct
      index input before after application supported
  obtain ⟨parsed, agreed, initial, completed, request, decoded, witnessed, began, agreementEq, key, signature, context, verified, actualStages⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.low configuration created credential
      index input before (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after)
        application (stages before.1.2) later rootSupported
  have both := actualStages.symm.trans (sameStages.symm.trans sourceStages)
  have singleton : [RegistrationNativePlatformPublicAdapterSourceTrace.Stage.beaconFirstRecord initial (.ok (.Ok completed))] =
      [RegistrationNativePlatformPublicAdapterSourceTrace.Stage.beaconFirstRecord sourceInitial (.ok (.Ok sourceCompleted))] := List.append_cancel_left both
  have stageEq := (List.cons.inj singleton).1
  injection stageEq with initialEq replyEq
  injection replyEq with completedReplyEq
  injection completedReplyEq with completedEq
  rw [initialEq] at began agreementEq key
  have receipt := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.of_witness configuration created credential correct
    agreed after.2.2 witnessed
  exact ⟨sourceInitial, sourceCompleted, origin, agreed, kind, installed, ordinal, positioned, began, agreementEq, ⟨parsed, request, decoded, key, signature, context, verified⟩, receipt⟩

/-- The maintained actual callback clock associates the installed Beacon birth with the original demand's exact source ordinal and literal Finish command. -/
theorem linked (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (before after : Joint) (index : Nat) (input : Slice U8) (application : Pqxdh.Bytes)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Clock configuration created credential before)
    (supported : (some application, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct
        (.inl (.inr (.finish index input)))).run before)) :
    ∃ (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
      (agreed : agreement.BeaconAgreement)
      (receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac agreed after.2.2),
      origin.birth = .beacon initial completed ∧
      (scan after.1.2 empty).roots = Function.update (scan before.1.2 empty).roots (.beacon index) (some origin) ∧
      initial.agreement = agreed ∧ Certificate (source := source) input initial ∧
      origin.birth.root = agreed.root ∧ receipt.root.sourceOrdinal = origin.callback ∧
      receipt.root.callback = some (.inl (.inr (.finish index input))) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.Positioned setup.source origin.birth := by
  obtain ⟨initial, completed, origin, agreed, kind, installed, ordinal, positioned, _began, agreementEq, certificate, ⟨receipt⟩⟩ :=
    built configuration created credential correct before after index input application supported
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support configuration created credential correct
    (.inl (.inr (.finish index input))) before after (some application) supported
  have collected : (some application, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation (.inl (.inr (.finish index input)))).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) := by
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] using paired.2
  have metadata := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low_clock setup checks rootImplementation
    (.inl (.inr (.finish index input)))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)
      (some application, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) collected
  have rootEq : origin.birth.root = agreed.root := by
    rw [kind]
    change initial.agreement.root = agreed.root
    rw [agreementEq]
  have sourceClock := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.source_clock before.1.2
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty empty rfl
  have sourceOrdinal : receipt.root.sourceOrdinal = origin.callback :=
    receipt.ordinal.trans (metadata.1.trans ((congrArg (fun position => position + 1) (clock.trans sourceClock)).trans ordinal.symm))
  exact ⟨initial, completed, origin, agreed, receipt, kind, installed, agreementEq, certificate, rootEq, sourceOrdinal,
    receipt.command.trans metadata.2, positioned⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationBirth


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationBirth.built' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationBirth.built

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationBirth.linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationBirth.linked
