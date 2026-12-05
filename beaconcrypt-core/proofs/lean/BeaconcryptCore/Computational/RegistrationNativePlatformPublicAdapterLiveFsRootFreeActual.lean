-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeEmbed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeRead
/-! The observed low callback is coupled to the actual root-joint source callback, including its original private trace and Book. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Getter returns the exact current masked native client and preserves pool, Book and collector trace. -/
theorem get_side
    (native : RegistrationNativeExperiment.State n KemSK source × P)
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace
      (RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State)) :
    ((side setup checks rootImplementation (.inl (.inr (.inl ())))).run
      ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)) =
      pure (RegistrationNativeKemServerState.project native.1,
        ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book), trace)) := by
  simp only [side, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot,
    RegistrationNativePlatformPublicAdapterArchivalRootClient.get, StateT.run,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation]
  change (fun result => (result.1, (result.2, trace))) <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
      (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential) setup
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient (n := n) (source := source) (E := E) (KemSK := KemSK)))).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project native, book) = _
  rw [RegistrationNativePlatformPublicAdapterLiveFsRootFreeEmbed.program]
  rw [RegistrationNativePlatformPublicAdapterLiveFsKemInterface.get_run created credential configuration native]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- On an arbitrary backend, getter masks the stored client as well as returning it; pool, Book and collector are retained. -/
theorem get_side_general
    (backend : RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace
      (RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State)) :
    ((side setup checks rootImplementation (.inl (.inr (.inl ())))).run ((backend, book), trace)) =
      pure (RegistrationNativeKemServerState.mask backend.1.1,
        (((RegistrationNativeKemServerState.mask backend.1.1, backend.1.2), backend.2), book), trace) := by
  simp [side, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot,
    RegistrationNativePlatformPublicAdapterArchivalRootClient.get,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.get,
    RegistrationNativeKemInterface.source, RegistrationNativeKemServerInterface.other, StateT.run]

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Pool reveal returns the indexed secret and records the exact reveal, preserving client, platform, Book and collector trace. -/
theorem reveal_side
    (backend : RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (trace : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace
      (RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State))
    (handle : Nat) :
    ((side setup checks rootImplementation (.inr handle)).run ((backend, book), trace)) =
      pure ((backend.2.keys[handle]?).map Prod.snd,
        (((backend.1, PqxdhLiveKemBirth.record (.reveal handle) ((backend.2.keys[handle]?).map Prod.snd) backend.2), book), trace)) := by
  simp [side, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot,
    RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation,
    RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, StateT.run]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.reveal_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.reveal_side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeActual.get_side_general
