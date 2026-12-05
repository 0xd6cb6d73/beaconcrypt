-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! A successful actual Accept produces a private exact dependency receipt for its retained token root. The original request, actual reached Extract Book entry, callback occurrence and opening backend are retained for analysis; the live token contains the source-cleared preimage field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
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



attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation

/-- Private exact demand provenance for the root of a literally retained registration. This analysis receipt is not part of a disclosure reply. -/
structure Receipt (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (accepted : agreement.ServerAgreement) (trace : Trace) where
  root : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root RootState
  present : root ∈ trace.roots
  pending : agreement.RootKdfPending
  requested : pending.request = .ok root.request
  replied : root.reply = .Some accepted.root.bytes
  resumed : pending.resume root.reply = .ok (.ServerComplete accepted)
  cleared : accepted.pending.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8
  ordinal : root.sourceOrdinal = trace.position
  command : root.callback = trace.active
  opening : root.callbackStart = trace.opening
  read : RegistrationNativePlatformPublicAdapterArchivalRootService.Read
  afterBook : Book
  reached : (root.reply, afterBook) ∈ support
    ((RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter hkdf hmac
      (PqxdhJointDhExtractFamily.actualExtract hmac) root.request).run root.before.2)
  appended : afterBook.2 = root.before.2.2 ++ [read]
  source : RegistrationNativePlatformPublicAdapterArchivalRootService.SourceReceipt hkdf root.request read
  installed : PqxdhRootTableInitialization.rootArray read.root = accepted.root.bytes

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The recorded completion derives its actual private demand Book entry and the installed token root internally from that same supported root leaf. -/
theorem of_witness (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (accepted : agreement.ServerAgreement) (trace : Trace)
    (witnessed : RegistrationNativePlatformPublicAdapterLiveDisclosureRootAgreementCut.Witness rootImplementation accepted trace) :
    Nonempty (Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted trace) := by
  obtain ⟨root, present, pending, requested, replied, resumed, cleared, ordinal, command, opening, after, supported⟩ := witnessed
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    StateT.run, support_map] at supported
  obtain ⟨⟨answer, afterBook⟩, called, same⟩ := supported
  have replyEq : answer = root.reply := congrArg Prod.fst same
  rw [replyEq] at called
  obtain ⟨read, appended, sourceReceipt, actualRoot⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalRootService.pending_reached setup.source setup.hmac correct pending
      root.request requested root.before.2 (root.reply, afterBook) called
  have installed := sourceReceipt.2.trans (Option.some.inj (actualRoot.symm.trans replied))
  exact ⟨⟨root, present, pending, requested, replied, resumed, cleared, ordinal, command, opening,
    read, afterBook, called, appended, sourceReceipt, installed⟩⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Actual collected raw Accept derives the original private root-demand receipt for the token it stores; no receipt, root or source-run premise is supplied. -/
theorem compiled (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before after : RootState × Trace) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run before)) :
    ∃ accepted,
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      Nonempty (Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted after.2) := by
  obtain ⟨accepted, witnessed, stored⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.compiled_accept
    configuration created credential input before after handle supported
  exact ⟨accepted, stored, of_witness configuration created credential correct accepted after.2 witnessed⟩

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The actual current native source callback retains that same complete root-backed token and projected poststate; the private receipt names the original request, whereas the stored source preimage is cleared. -/
theorem native (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before : NativeState × P) (book : Book) (trace : Trace) (handle : Nat)
    (after : RootState × Trace)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
            ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before, book), trace))) :
    ∃ accepted current,
      Nonempty (Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted after.2) ∧
      (some handle, current) ∈ support
        ((RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential
          (.inl (.inr (.accept input)))).run before) ∧
      current.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      RegistrationNativePlatformPublicAdapterArchivalKemNative.project current =
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.erase after := by
  obtain ⟨accepted, current, witnessed, called, stored, projected⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootToken.native_accept configuration created credential correct
      input before book trace handle after supported
  exact ⟨accepted, current, of_witness configuration created credential correct accepted after.2 witnessed,
    called, stored, projected⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The selected retained-token receipt is tied to its literal successful Accept occurrence and opening backend, without requiring freshness or inequality of root bytes or receipt records. -/
theorem marked (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before after : RootState × Trace) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
          (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run before)) :
    ∃ accepted, ∃ receipt : Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted after.2,
      after.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      receipt.root.callback = some (.inl (.inr (.accept input))) ∧
      receipt.root.callbackStart = some before.1 ∧ receipt.root.sourceOrdinal = before.2.position + 1 := by
  obtain ⟨accepted, stored, ⟨receipt⟩⟩ := compiled configuration created credential correct input before after handle supported
  simp only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source] at supported
  have within := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program rootImplementation
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks (.inl (.inr (.accept input))))
      (before.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter
        (.inl (.inr (.accept input))) before.1 before.2) (some handle, after) supported
  exact ⟨accepted, receipt, stored, receipt.command.trans within.active, receipt.opening.trans within.opening,
    receipt.ordinal.trans within.position⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.of_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.of_witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.marked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.marked
