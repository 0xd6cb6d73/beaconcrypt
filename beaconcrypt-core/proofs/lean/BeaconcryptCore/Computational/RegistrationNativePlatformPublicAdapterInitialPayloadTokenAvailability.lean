-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame
/-! Public token availability is derived from the same actual SDK carrier and callback outcomes. It is an observation invariant, never a secret-aware challenge selector or a whole-run premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (OrdinarySpec SourceSpec project)
open RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel (Base baseHandler sourceObjects)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenTable (available)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter (typedUpdate rawUpdate)
private theorem update_same (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query) (before : Nat → Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.availability query reply before = typedUpdate query reply before := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> first
    | rfl
    | (cases reply with
       | fail error | div => rfl
       | ok value => cases value <;> rfl)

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

def table (before : AuditState) : Nat → Bool := available before.1.1.server.sessions

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Presence of each actual source token is exactly the corresponding native successful-session slot's presence. -/
theorem source_presence (before : Base (n := n) configuration created credential) :
    (fun handle => ((sourceObjects configuration created credential before).tokens handle).isSome) = table before.1 := by
  funext handle
  have slot := RegistrationNativePlatformPublicAdapterLiveDisclosureCarrierFields.token_registration
    configuration.view configuration.views setup.joint created credential before.1.1 before.2.base handle
  simpa only [Option.isSome_map, sourceObjects,
    RegistrationNativePlatformPublicAdapterInitialPayloadSourceModel.basePhysical,
    RegistrationNativePlatformPublicAdapterAuditLowModel.physical,
    RegistrationNativePlatformPublicAdapterAuditModel.physical,
    RegistrationNativePlatformPublicAdapterDispatcherCore.physical,
    RegistrationNativePlatformPublicAdapterSourceRuntime.objects,
    RegistrationNativePlatformPublicAdapterPhysicalBackend.normalize,
    RegistrationNativePlatformPublicAdapterStore.erase, table, available] using congrArg Option.isSome slot

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual typed audit instrumentation retains exactly the independently proved public token transition. -/
theorem typed_step (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : AuditState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × AuditState)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterTypedAudit.handler auditTyped auditFailure query).run before)) :
    table result.2 = typedUpdate query result.1 (table before) := by
  simp only [RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, support_map, Set.mem_image] at supported
  obtain ⟨sampled, called, rfl⟩ := supported
  simp only [RegistrationNativePlatformPublicAdapterAuditModel.typed, RegistrationNativePlatformPackedState.pack,
    StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, reached, rfl⟩ := called
  have law := RegistrationNativePlatformPublicAdapterInitialPayloadTokenFrame.query setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional
    query before.1.1 before.1.2 actual reached
  change available actual.1.2.server.sessions = typedUpdate query actual.1.1 (available before.1.1.server.sessions)
  exact law.trans (update_same query actual.1.1 (available before.1.1.server.sessions))

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The original raw typed callback has the exact public availability update on every supported result. -/
theorem raw_step (query : RegistrationNativeInterface.Spec.Domain) (before : AuditState)
    (result : RegistrationNativeInterface.Spec.Range query × AuditState)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditModel.raw configuration created credential query).run before)) :
    table result.2 = rawUpdate query result.1 (table before) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter.raw RegistrationNativeConcreteCodec.wire
    (RegistrationNativePlatformPublicAdapterTypedAudit.handler auditTyped auditFailure) table
    (typed_step configuration created credential) query before result supported

/-- Every actual public SDK callback updates source token presence using only its original command and public projected reply. -/
theorem public_step (query : OrdinarySpec.Domain) (before : Base (n := n) configuration created credential)
    (result : SourceSpec.Range query × Base (n := n) configuration created credential)
    (supported : result ∈ support ((baseHandler configuration created credential (.inl query)).run before)) :
    (fun handle => ((sourceObjects configuration created credential result.2).tokens handle).isSome) =
      RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.availability query (project query result.1)
        (fun handle => ((sourceObjects configuration created credential before).tokens handle).isSome) := by
  have reached : (result.1, result.2.1) ∈ support
      (Prod.map id (RegistrationNativePlatformExtractedSdkPublic.project
        (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)) <$>
        (baseHandler configuration created credential (.inl query)).run before) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  unfold baseHandler at reached
  rw [RegistrationNativePlatformExtractedSdkPublic.query,
    RegistrationNativePlatformPublicAdapterAuditLowModel.public_query] at reached
  rw [source_presence, source_presence]
  have rawLaw : table result.2.1 = rawUpdate (RegistrationNativePlatformPublicAdapterInterface.nativeCore query)
      (RegistrationNativePlatformPublicAdapterInitialPayloadDesignation.nativeReply query result.1) (table before.1) := by
    cases query with
    | inl coin => exact raw_step configuration created credential (.inl coin) before.1 (result.1, result.2.1) reached
    | inr command =>
      exact raw_step configuration created credential
        (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) before.1 (result.1, result.2.1) reached
  exact rawLaw.trans (RegistrationNativePlatformPublicAdapterInitialPayloadTokenAdapter.public_update query result.1 (table before.1))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.source_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.source_presence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.raw_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.raw_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.public_step
