-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
/-! Actual typed, raw, low and maintained logged callbacks retain complete token contents or introduce their fresh successful-session handle. The same sampled packet and source carrier are used throughout; source correspondence is derived internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame (Extension introduced)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter (rawIntroduced)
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



local notation "AuditState" => RegistrationNativePlatformPublicAdapterAuditLowModel.State n KemSK P source
local notation "auditTyped" => RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential
local notation "auditFailure" => RegistrationNativePlatformPublicAdapterAuditModel.failure credential


def table (before : AuditState) : List (Option peer.ConsumedRegistration) := before.1.1.server.sessions

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual audit bookkeeping retains every native token value and the fresh returned handle. -/
theorem typed_step (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : AuditState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × AuditState)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterTypedAudit.handler auditTyped auditFailure query).run before)) :
    Extension (table before) (table result.2) (introduced query result.1) := by
  simp only [RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨sampled, called, rfl⟩ := supported
  simp only [RegistrationNativePlatformPublicAdapterAuditModel.typed, RegistrationNativePlatformPackedState.pack,
    StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, reached, rfl⟩ := called
  exact RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame.query setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional
    query before.1.1 before.1.2 actual reached

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual raw parsing preserves complete native session provenance, including malformed refusals. -/
theorem raw_step (query : RegistrationNativeInterface.Spec.Domain) (before : AuditState)
    (result : RegistrationNativeInterface.Spec.Range query × AuditState)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditModel.raw configuration created credential query).run before)) :
    Extension (table before) (table result.2) (rawIntroduced query result.1) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter.raw RegistrationNativeConcreteCodec.wire
    (RegistrationNativePlatformPublicAdapterTypedAudit.handler auditTyped auditFailure) table
    (typed_step configuration created credential) query before result supported

def lowIntroduced : (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) →
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query → Option Nat
  | .inl (.inr (.accept _)), reply => reply
  | _, _ => none

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The actual public and private refused low callbacks inherit the same full token-content extension. -/
theorem low_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : AuditState)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × AuditState)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditLowModel.model configuration created credential query).run before)) :
    Extension (table before) (table result.2) (lowIntroduced query result.1) := by
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.model at supported
  rw [QueryImpl.apply_compose] at supported
  cases query with
  | inl query => cases query with
    | inl coin =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      exact raw_step configuration created credential (.inl coin) before result supported
    | inr command =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] at supported
      have law := raw_step configuration created credential
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) before result supported
      cases command <;> exact law
  | inr refused => cases refused with
    | serverSend identifier bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact raw_step configuration created credential (.inr (.serverSend identifier bytes)) before result supported
    | beaconSend owner bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] at supported
      exact raw_step configuration created credential (.inr (.beaconSend owner bytes)) before result supported

local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential

/-- Complete native session content and fresh ordinal provenance hold for the maintained logged callback on its actual sampled packet. -/
theorem logged_step (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    Extension (table before.1.1) (table after.1.1) (lowIntroduced query reply) := by
  have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simp only [simulateQ_spec_query] at erased
  have sdk : (reply, after.1) ∈ support
      ((RegistrationNativePlatformExtractedSdkPublic.handler Private model calls query).run before.1) := by
    rw [← erased, support_map]
    exact ⟨(reply, after), supported, rfl⟩
  have audit : (reply, after.1.1) ∈ support ((model query).run before.1.1) := by
    have law := RegistrationNativePlatformExtractedSdkPublic.query Private model calls query before.1
    simp only [RegistrationNativePlatformExtractedSdkPublic.project] at law
    rw [← law, support_map]
    exact ⟨(reply, after.1), sdk, rfl⟩
  exact low_step configuration created credential query before.1.1 (reply, after.1.1) audit


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Each source token contains exactly the complete current native successful-session registration. -/
theorem source_tokens (before : Base) (handle : Nat) :
    ((RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before)).tokens handle).map
        (fun token => token.registration) = ((table before.1.1)[handle]?).join := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_registration
    configuration.view configuration.views setup.joint created credential before.1.1.1 before.1.2.base handle
  simpa only [RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState,
    RegistrationNativePlatformPublicAdapterLoggedCommon.physical,
    RegistrationNativePlatformPublicAdapterAuditLowModel.physical,
    RegistrationNativePlatformPublicAdapterAuditModel.physical,
    RegistrationNativePlatformPublicAdapterDispatcherCore.physical,
    RegistrationNativePlatformPublicAdapterSourceRuntime.objects,
    RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize,
    RegistrationNativePlatformPublicAdapterStore.erase, table] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.raw_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.raw_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.low_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.low_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.logged_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.logged_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens
