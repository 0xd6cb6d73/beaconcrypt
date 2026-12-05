-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryOwnerInvariants
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditLowModel
/-! Literal configured source callbacks preserve actual generated KEM-row ownership and scalar/prekey coherence. The exact extracted-handler source equation is instantiated from individual configuration fields; no callback invariant or source correspondence is supplied by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative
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
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformOwnerInvariants (Holds)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-- The exact packed configured typed callback preserves both source owner invariants through every writer, refusal and corrected Finish path. -/
theorem typed (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : Native × P) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (Native × P))
    (prior : Holds setup before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential query).run before)) :
    Holds setup result.2.1 := by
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
  exact RegistrationNativePlatformOrdinaryOwnerInvariants.handler setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    query before.1 actual.1.2 before.2 actual.2 actual.1.1 prior called

/-- Arbitrary adaptive typed work retains actual owner coherence through the same full native/platform continuation. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : Native × P) (result : A × (Native × P)) (prior : Holds setup before.1)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential) work).run before)) :
    Holds setup result.2.1 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Holds setup current.1)
    (fun query current held actual called => typed configuration created credential query current actual held called)
    work before prior result supported

/-- The literal raw decoder preserves actual owner coherence, including malformed inputs and every decoded adaptive callback. -/
theorem raw (query : RegistrationNativeInterface.Spec.Domain)
    (before : Native × P) (result : RegistrationNativeInterface.Spec.Range query × (Native × P))
    (prior : Holds setup before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native configuration created credential query)).run before)) :
    Holds setup result.2.1 := by
  have expanded : RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterDispatcherCore.native (n := n) configuration created credential query) =
      simulateQ (RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential)
        (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire query) := by
    unfold RegistrationNativePlatformPublicAdapterDispatcherCore.native RegistrationNativePlatformPublicAdapterRawModel.raw
    rw [QueryImpl.apply_compose, RegistrationNativePlatformPackedState.simulate_pack]
    rfl
  rw [expanded] at supported
  exact program configuration created credential _ before result prior supported

/-- The full low parser, including original public operations and refused oversized raw requests, preserves actual owner coherence. -/
theorem core (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Native × P) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (Native × P))
    (prior : Holds setup before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before)) :
    Holds setup result.2.1 := by
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel at supported
  rw [QueryImpl.apply_compose] at supported
  exact PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => Holds setup current.1)
    (fun query current held actual called => raw configuration created credential query current actual held called)
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query) before prior result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionOwnersNative.core
