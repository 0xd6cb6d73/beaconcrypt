-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDesignation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditExecution
/-! Successful initial-public designation receipts remain included in the actual chronological typed audit through the complete old test/fresh and live-read interface. The exact pre-Build carrier retains the same receipt subset. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadDesignation (typedReceipts publicReceipts rawReceipt nativeReply)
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
local notation "Base" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential
local notation "wire" => RegistrationNativeConcreteCodec.wire

/-- A literal logged public SDK callback appends exactly its actual successful public receipt to the same typed audit. -/
theorem public_step (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Base) (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.SourceSpec.Range query × Base)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential (.inl query)).run before)) :
    typedReceipts result.2.1.1.2 = typedReceipts before.1.1.2 ++
      (rawReceipt wire (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) (nativeReply query result.1)).toList := by
  have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl query)) before
  simp only [simulateQ_spec_query] at erased
  have sdk : (result.1, result.2.1) ∈ support
      ((RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.baseHandler configuration created credential (.inl query)).run before.1) := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.baseHandler
    rw [← erased, support_map]
    exact ⟨result, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.public_step configuration created credential query before.1 (result.1, result.2.1) sdk

/-- Every actual original low callback retains all earlier successful designation receipts, including private oversized analysis sends. -/
theorem low_monotone (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    typedReceipts before.1.1.2 ⊆ typedReceipts after.1.1.2 := by
  cases query with
  | inl query =>
    rw [public_step configuration created credential query before (reply, after) supported]
    exact List.subset_append_left _ _
  | inr query =>
    have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inr query)) before
    simp only [simulateQ_spec_query] at erased
    have sdk : (reply, after.1) ∈ support
        ((RegistrationNativePlatformExtractedSdkPublic.handler Private model calls (.inr query)).run before.1) := by
      rw [← erased, support_map]
      exact ⟨(reply, after), supported, rfl⟩
    have audit : (reply, after.1.1) ∈ support ((model (.inr query)).run before.1.1) := by
      have law := RegistrationNativePlatformExtractedSdkPublic.query Private model calls (.inr query) before.1
      simp only [RegistrationNativePlatformExtractedSdkPublic.project] at law
      rw [← law, support_map]
      exact ⟨(reply, after.1), sdk, rfl⟩
    cases query with
    | serverSend key bytes oversized =>
      rw [RegistrationNativePlatformPublicAdapterAuditLowModel.server_query] at audit
      unfold RegistrationNativePlatformPublicAdapterAuditModel.raw at audit
      have appended := RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.raw_supported wire
        (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
        (RegistrationNativePlatformPublicAdapterAuditModel.failure credential) (.inr (.serverSend key bytes)) before.1.1 (reply, after.1.1) audit
      simp only [rawReceipt, Option.toList_none, List.append_nil] at appended
      rw [appended]
    | beaconSend owner bytes oversized =>
      rw [RegistrationNativePlatformPublicAdapterAuditLowModel.beacon_query] at audit
      unfold RegistrationNativePlatformPublicAdapterAuditModel.raw at audit
      have appended := RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.raw_supported wire
        (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
        (RegistrationNativePlatformPublicAdapterAuditModel.failure credential) (.inr (.beaconSend owner bytes)) before.1.1 (reply, after.1.1) audit
      simp only [rawReceipt, Option.toList_none, List.append_nil] at appended
      rw [appended]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.public_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.low_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadHighDesignation.low_monotone
