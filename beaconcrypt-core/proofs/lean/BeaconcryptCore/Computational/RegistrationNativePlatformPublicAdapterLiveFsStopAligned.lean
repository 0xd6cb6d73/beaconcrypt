-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster
/-! Owner/KEM alignment (`KemTargetRoutingRoster.Aligned`: one pool row per retained Beacon owner, the owner at index `i` holds KEM creation `i`, and the generated-row ownership and scalar/prekey coherence of `RegistrationNativePlatformOwnerInvariants`) is kept by every actual configured live callback. The configured typed callback is rewritten to the ordinary native handler by the exact extracted-handler source equation (`RegistrationNativePlatformExtractedExperiment.handler_source`, instantiated from the configuration fields), where `KemTargetRoutingRoster.typed_aligned` applies; the raw decoder, the full low parser and the joint root/source callback of the live record model follow by support induction and the existing core marginal of the joint callback. No callback invariant or source correspondence is supplied by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster (Aligned)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-- The exact packed configured typed callback keeps owner/KEM alignment. -/
theorem typed (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : Native × P) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (Native × P))
    (prior : Aligned setup before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential query).run before)) :
    Aligned setup result.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterAuditModel.typed, RegistrationNativePlatformPackedState.pack,
    StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  unfold RegistrationNativePlatformPublicAdapterRawModel.typed at called
  rw [RegistrationNativePlatformExtractedExperiment.handler_source setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at called
  apply RegistrationNativePlatformPublicAdapterKemTargetRoutingRoster.typed_aligned setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    query before _ prior
  simp only [RegistrationNativePlatformOrdinaryKemClientJournal.actual, RegistrationNativePlatformPackedState.pack, StateT.run,
    support_map]
  exact ⟨actual, called, rfl⟩

/-- Arbitrary adaptive typed work keeps owner/KEM alignment. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : Native × P) (result : A × (Native × P)) (prior : Aligned setup before.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential) work).run before)) :
    Aligned setup result.2.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Aligned setup current.1)
    (fun query current held actual called => typed configuration created credential query current actual held called)
    work before prior result supported

/-- The literal raw decoder keeps owner/KEM alignment, including malformed inputs. -/
theorem raw (query : RegistrationNativeInterface.Spec.Domain)
    (before : Native × P) (result : RegistrationNativeInterface.Spec.Range query × (Native × P))
    (prior : Aligned setup before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native configuration created credential query)).run before)) :
    Aligned setup result.2.1 := by
  have expanded : RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native (n := n) configuration created credential query) =
      simulateQ (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
        (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire query) := by
    unfold RegistrationNativePlatformPublicAdapterDispatcherCore.native RegistrationNativePlatformPublicAdapterRawModel.raw
    rw [QueryImpl.apply_compose, RegistrationNativePlatformPackedState.simulate_pack]
    rfl
  rw [expanded] at supported
  exact program configuration created credential _ before result prior supported

/-- The full low parser keeps owner/KEM alignment. -/
theorem core (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Native × P) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (Native × P))
    (prior : Aligned setup before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before)) :
    Aligned setup result.2.1 := by
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel at supported
  rw [QueryImpl.apply_compose] at supported
  exact PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Aligned setup current.1)
    (fun query current held actual called => raw configuration created credential query current actual held called)
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query) before prior result supported

variable [PublicWrapperPlatform.CryptoOperations]

/-- Each actual joint root/source callback of the live record model keeps owner/KEM alignment of its native state. -/
theorem joint (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Aligned setup before.1.1.1.1.1)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct selected).run before)) :
    Aligned setup after.1.1.1.1.1 := by
  have paired := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support
    configuration created credential correct selected before after reply supported
  have projected : (reply, after.1.1.1.1) ∈ support
      ((fun result => (result.1, result.2.1.1.1)) <$>
        (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential selected).run before.1) := by
    rw [support_map]
    exact ⟨(reply, after.1), paired.1, rfl⟩
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal] at projected
  exact core configuration created credential selected before.1.1.1.1 (reply, after.1.1.1.1) prior projected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.core

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopAligned.joint
