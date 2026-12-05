-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! A successful actual Accept allocates the session at its opening table frontier. Root-demand metadata carries that same opening backend and callback occurrence, so association uses the actual fresh handle rather than equality or inversion of root bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle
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


omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual source acceptance returns the successful-session frontier of its own opening native state. Private audit data is introduced and erased internally. -/
theorem core_accept (input : Slice U8) (before after : NativeState × P) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential
        (.inl (.inr (.accept input)))).run before)) :
    handle = before.1.server.sessions.length := by
  let initial : RegistrationNativePlatformPublicAdapterAuditLowModel.State n KemSK P source :=
    (before, RegistrationNativePlatformPublicAdapterTypedAudit.empty)
  have law := RegistrationNativePlatformPublicAdapterAuditLowModel.native_query configuration created credential
    (.inl (.inr (.accept input))) initial
  rw [← law, support_map] at supported
  obtain ⟨result, called, same⟩ := supported
  have extension := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.low_step
    configuration created credential (.inl (.inr (.accept input))) initial result called
  have replyEq : result.1 = some handle := congrArg Prod.fst same
  exact (extension.fresh handle replyEq).1

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The actual collected successful low Accept has the same fresh handle as the source native callback, with no root-byte comparison. -/
theorem collected_accept (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before : NativeState × P) (book : Book) (trace : Trace) (handle : Nat)
    (after : RootState × Trace)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
            ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace))) :
    handle = before.1.server.sessions.length := by
  obtain ⟨actual, reached, replyEq, _projected⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.supported_source configuration created credential correct
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))) before book trace (some handle, after) supported
  rcases actual with ⟨reply, last⟩
  simp only [simulateQ_spec_query] at reached
  change reply = some handle at replyEq
  rw [replyEq] at reached
  exact core_accept configuration created credential input before last handle reached

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every new root hit of the same actual successful Accept carries its own opening backend and exact fresh session frontier. Equal root bytes across other callbacks do not change this association. -/
theorem root_accept (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before : NativeState × P) (book : Book) (trace : Trace) (handle : Nat)
    (after : RootState × Trace)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
            ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace)))
    (root : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root RootState)
    (present : root ∈ after.2.roots) (new : root ∉ trace.roots) :
    ∃ opening : RootState,
      root.callbackStart = some opening ∧ root.callback = some (.inl (.inr (.accept input))) ∧
      root.sourceOrdinal = trace.position + 1 ∧
      handle = (RegistrationNativeKemServerState.toNative opening.1.1.1 opening.1.2).server.sessions.length := by
  have frontier := collected_accept configuration created credential correct input before book trace handle after supported
  have callback : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation
        (.inl (.inr (.accept input)))).run
          ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace)) := by
    simpa only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] using supported
  have marked := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.low_root setup checks rootImplementation
    (.inl (.inr (.accept input))) ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace)
      (some handle, after) callback root present new
  exact ⟨(RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), marked.2.2, marked.2.1, marked.1, frontier⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.core_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.core_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.collected_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.collected_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.root_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCallbackHandle.root_accept
