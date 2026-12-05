-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! Actual raw Accept parsing and private boundary compilation retain the same source root-backed token. Real native support and complete token-content correspondence are derived internally through the existing uniform-only source projection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl
private theorem map_apply {T A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT T m A) (before : T) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before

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



attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation
local notation "collector" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal current raw Accept parsing either refuses or stores the same reached agreement whose exact root-demand reply is privately recorded. -/
theorem low_accept (input : Slice U8) (before after : RootState × Trace) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation
        (.inl (.inr (.accept input)))).run before)) :
    ∃ accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [StateT.run, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low,
    RegistrationNativePlatformPublicAdapterArchivalRootTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter] at supported
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) with
  | none =>
    simp only [parsed, simulateQ_pure, pure_apply, mem_support_pure_iff, Prod.mk.injEq] at supported
    cases supported.1
  | some packet =>
    simp only [parsed, simulateQ_map, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler, map_apply, support_map] at supported
    obtain ⟨⟨word, middle⟩, called, same⟩ := supported
    cases word with
    | fail error =>
      have impossible : (none : Option Nat) = some handle := congrArg Prod.fst same
      cases impossible
    | div =>
      have impossible : (none : Option Nat) = some handle := congrArg Prod.fst same
      cases impossible
    | ok optional =>
      have replyEq : optional = some handle := congrArg Prod.fst same
      subst optional
      have states : middle = after := congrArg Prod.snd same
      subst middle
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetain.typed_accept configuration created credential
        packet _ after handle called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The literal privately noted/collected compiled callback stores its exact reached root-backed token, with no supplied input/reply/root equation. -/
theorem compiled_accept (input : Slice U8) (before after : RootState × Trace) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run before)) :
    ∃ accepted, RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] at supported
  exact low_accept configuration created credential input before after handle supported

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The actual native source callback retains the same complete token whose private collector records the exact original getter and installed root reply. Source support and token-content correspondence are derived internally. -/
theorem native_accept (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before : NativeState × P) (book : Book) (trace : Trace) (handle : Nat)
    (after : RootState × Trace)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
            ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace))) :
    ∃ accepted current,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted after.2 ∧
      (some handle, current) ∈ support
        ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential
          (.inl (.inr (.accept input)))).run before) ∧
      current.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      RegistrationNativePlatformPublicAdapterArchivalKemNative.project current =
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.erase after := by
  obtain ⟨accepted, witnessed, stored⟩ := compiled_accept configuration created credential input
    ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace) after handle supported
  obtain ⟨⟨reply, current⟩, called, replyEq, projected⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.supported_source configuration created credential correct
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))) before book trace (some handle, after) supported
  simp only [simulateQ_spec_query] at called
  change reply = some handle at replyEq
  rw [replyEq] at called
  have sessions := congrArg (fun value : Backend => value.1.1.server.sessions) projected
  change current.1.server.sessions = after.1.1.1.1.server.sessions at sessions
  exact ⟨accepted, current, witnessed, called, by rw [sessions]; exact stored, projected⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.low_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.low_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.compiled_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.compiled_accept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.native_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.native_accept
