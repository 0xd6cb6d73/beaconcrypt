-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention
/-! The joined source tape's successful authentication receipt names the same actual Accept root-demand occurrence. Historical membership is separate from equality of root bytes or invertibility of public keys. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication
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



local notation "State" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology (scan empty)

/-- A successful actual source Accept internally links its exact authentication ordinal, retained token and original private root recipe at that same occurrence. -/
theorem accepted (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before after : State) (handle : Nat)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Clock configuration created credential before)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct (.inl (.inr (.accept input)))).run before)) :
    ∃ accepted, ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
      (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted after.2.2,
      (scan after.1.2 empty).tokens handle = some ⟨receipt.root.sourceOrdinal, input, (⟨accepted⟩ : peer.ConsumedRegistration)⟩ ∧
      receipt.root.callback = some (.inl (.inr (.accept input))) ∧
      receipt.root.callbackStart = some (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1 := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct (.inl (.inr (.accept input))) before after (some handle) supported
  have collected : (some handle, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) ∈ support
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
        (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) := by
    simpa only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler, QueryImpl.apply_compose] using paired.2
  obtain ⟨accepted, receipt, stored, command, opening, ordinal⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.marked
    configuration created credential correct input _ _ handle collected
  dsimp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState] at receipt
  change after.1.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) at stored
  have projection := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens
    configuration created credential after.1 handle
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.table at projection
  rw [stored] at projection
  change ((RegistrationNativePlatformPublicAdapterSourceRuntime.objects
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1)).tokens handle).map
      (fun token => token.registration) = some (⟨accepted⟩ : peer.ConsumedRegistration) at projection
  obtain ⟨token, found, registrationEq⟩ := Option.map_eq_some_iff.mp projection
  refine ⟨accepted, receipt, ?_, command, opening⟩
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyStep.callback configuration created credential
    (.inl (.inr (.accept input))) before.1 after.1 (some handle) empty paired.1]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.accept input handle _ token _ found]
  have sameOrdinal : receipt.root.sourceOrdinal = (scan before.1.2 empty).position + 1 :=
    ordinal.trans (congrArg (fun position => position + 1) clock)
  simp only [Function.update_self, registrationEq, sameOrdinal]

/-- Actual current source callbacks retain every earlier private root occurrence while preserving all real query and reply branches. -/
theorem query_prefix (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.Prefix before.2.2 after.2.2 := by
  have called := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct query before after reply supported).2
  have collected : (reply, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) ∈ support
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation query).run
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) := by
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] using called
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.low_prefix setup checks rootImplementation query _ _ collected

/-- The root receipt retains the same actual fresh successful-session handle as its opening backend, independently of repeated root or packet values. -/
theorem accepted_handle (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before after : State) (handle : Nat)
    (clock : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock.Clock configuration created credential before)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct (.inl (.inr (.accept input)))).run before)) :
    ∃ accepted, ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
      (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted after.2.2,
      (scan after.1.2 empty).tokens handle = some ⟨receipt.root.sourceOrdinal, input, (⟨accepted⟩ : peer.ConsumedRegistration)⟩ ∧
      receipt.root.callback = some (.inl (.inr (.accept input))) ∧
      ∃ opening : RootState, receipt.root.callbackStart = some opening ∧ handle = opening.1.1.1.server.sessions.length := by
  obtain ⟨accepted, receipt, recorded, command, opening⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted
    configuration created credential correct input before after handle clock supported
  have called := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct (.inl (.inr (.accept input))) before after (some handle) supported).2
  have collected : (some handle, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) ∈ support
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
        (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before)) := by
    simpa only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler, QueryImpl.apply_compose] using called
  have frontier := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.collected_accept
    configuration created credential correct input before.1.1.1.1 before.2.1 before.2.2 handle
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential after) collected
  exact ⟨accepted, receipt, recorded, command,
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before).1, opening, frontier⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootAuthentication.accepted_handle
