-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPackingCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationOptional
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The actual complete successful pending Beacon Finish derives its original root occurrence and exact reached first-record descriptor. Its actual source owner/environment wrapper and installation remain in the execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish
private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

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



local notation "Stage" => RegistrationNativePlatformPublicAdapterSourceTrace.Stage

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete actual Finish success jointly retains its original root occurrence, exact first-record initializer, original pending binding and literal verified ML request. The source packet is derived internally; no Ed-signature gate or root-equality selector is introduced. -/
theorem finish (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (after : Collected) (application : Pqxdh.Bytes) (past later : List Stage)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : before.1.1.1.1.1.beacons[index]? = some owner)
    (phase : owner.phase = .initSent pending oneTime)
    (supported : ((.ok (some application), later), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
          ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
            (n := n) (E := E) setup wire id index packet).run past))).run
              (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before))) :
    ∃ (parsed : registration.ResponsePacket) (agreed : agreement.BeaconAgreement)
      (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (request : registration.MldsaVerificationRequest),
      packet = some parsed ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness rootImplementation agreed after.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      initial.agreement.binding.server_pin = pending.binding.server_pin ∧
      request.public_key = initial.agreement.binding.server_pin.public_key ∧
      request.signature = parsed.signature ∧ request.context = authentication.SIGNING_CONTEXT ∧
      RegistrationAuthenticationShared.verifyMldsa source.verify request = true ∧
      later = past ++ [.beaconFirstRecord initial (.ok (.Ok completed))] := by
  obtain ⟨oldAgreed, oldInitial, oldCompleted, witnessed, _oldBegan, oldLiteral, oldTape⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishBirth.finish
      configuration created credential wire index packet before after application past later owner pending oneTime selected phase supported
  obtain ⟨owners, environment, middle, called, _traceEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconPackingCut.nested configuration created credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish
        (n := n) (E := E) setup wire id index packet) past later before after (.ok (some application)) supported
  have ownerSelected : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1.1.1.1.beacons[index]? = some owner := selected
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active_factor setup wire id index owner pending oneTime
    packet past _ ownerSelected phase] at called
  obtain ⟨parsed, agreed, initial, completed, request, present, began, agreementEq, binding, key, signature, context, verified, tape⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationOptional.active setup wire rootImplementation index owner pending oneTime
      (RegistrationNativePlatformExtractedSdkFinish.decodedPacket packet) past later _ owners _ environment
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before) middle application called
  have parsedEq : packet = some parsed := by
    cases packet with
    | none => cases present
    | some value =>
      injection present with same
      exact congrArg some same
  have sameStages := List.append_cancel_left (tape.symm.trans oldTape)
  have sameStage := (List.cons.inj sameStages).1
  injection sameStage with sameInitial _sameCompleted
  have sameAgreed : agreed = oldAgreed := agreementEq.symm.trans
    ((congrArg (fun state : registration.BeaconInitialKdf => state.agreement) sameInitial).trans oldLiteral)
  rw [← sameAgreed] at witnessed
  exact ⟨parsed, agreed, initial, completed, request, parsedEq, witnessed, began, agreementEq,
    binding, key, signature, context, verified, tape⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual raw Finish parsing retains the same actual initializer, root receipt, literal decoded response and verified pinned ML request. -/
theorem free (index : Nat) (input : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (after : Collected) (application : Pqxdh.Bytes) (past later : List Stage)
    (supported : ((some application, later), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.free (n := n) (source := source) (E := E)
          setup checks (.inl (.inr (.finish index input)))).run past)).run
            (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before))) :
    ∃ (parsed : registration.ResponsePacket) (agreed : agreement.BeaconAgreement)
      (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (request : registration.MldsaVerificationRequest),
      RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) = some parsed ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness rootImplementation agreed after.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      request.public_key = initial.agreement.binding.server_pin.public_key ∧
      request.signature = parsed.signature ∧ request.context = authentication.SIGNING_CONTEXT ∧
      RegistrationAuthenticationShared.verifyMldsa source.verify request = true ∧
      later = past ++ [.beaconFirstRecord initial (.ok (.Ok completed))] := by
  obtain ⟨owner, pending, oneTime, selected, phase⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free configuration created credential index input past before
      ((some application, later), after) application supported rfl
  obtain ⟨actual, called, success, tapeEq, backendEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.free_support configuration created credential index input past before
      ((some application, later), after) application supported rfl
  have same : actual = ((.ok (some application), later), after) := by
    apply Prod.ext
    · exact Prod.ext success tapeEq
    · exact backendEq
  rw [same] at called
  change ((.ok (some application), later), after) ∈ support
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish (n := n) (E := E) setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) id index
            (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input))).run past))).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential
        before)) at called
  obtain ⟨parsed, agreed, initial, completed, request, present, witnessed, began, literal,
      _binding, key, signature, context, verified, tape⟩ := finish configuration created credential
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      index (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input))
        before after application past later owner pending oneTime selected phase called
  exact ⟨parsed, agreed, initial, completed, request, present, witnessed, began, literal,
    key, signature, context, verified, tape⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual low Finish callback retains its literal decoded response, same initializer and original root receipt together with the mandatory pinned ML verification. -/
theorem low (index : Nat) (input : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (after : Collected) (application : Pqxdh.Bytes) (past later : List Stage)
    (supported : (some application, (after, later)) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation
        (.inl (.inr (.finish index input)))).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before, past))) :
    ∃ (parsed : registration.ResponsePacket) (agreed : agreement.BeaconAgreement)
      (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (request : registration.MldsaVerificationRequest),
      RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) = some parsed ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness rootImplementation agreed after.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      request.public_key = initial.agreement.binding.server_pin.public_key ∧
      request.signature = parsed.signature ∧ request.context = authentication.SIGNING_CONTEXT ∧
      RegistrationAuthenticationShared.verifyMldsa source.verify request = true ∧
      later = past ++ [.beaconFirstRecord initial (.ok (.Ok completed))] := by
  obtain ⟨owner, pending, oneTime, selected, phase⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low configuration created credential index input past before
      (some application, (after, later)) application supported rfl
  obtain ⟨actual, called, success, tapeEq, backendEq⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFinishPhase.low_support configuration created credential index input past before
      (some application, (after, later)) application supported rfl
  have same : actual = ((.ok (some application), later), after) := by
    apply Prod.ext
    · exact Prod.ext success tapeEq
    · exact backendEq
  rw [same] at called
  change ((.ok (some application), later), after) ∈ support
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLogged.finish (n := n) (E := E) setup
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) id index
            (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input))).run past))).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.entered configuration created credential before
          (.inl (.inr (.finish index input)))))) at called
  obtain ⟨parsed, agreed, initial, completed, request, present, witnessed, began, literal,
      _binding, key, signature, context, verified, tape⟩ := finish configuration created credential
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      index (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input))
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconStageLow.entered configuration created credential before
          (.inl (.inr (.finish index input)))) after application past later owner pending oneTime selected phase called
  exact ⟨parsed, agreed, initial, completed, request, present, witnessed, began, literal,
    key, signature, context, verified, tape⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationFinish.low
