-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding
/-! Exact successful retained Word bindings identify the literal agreement stored in the same native session slot. The concrete retain implementation supplies the ownership law; no relation between key bytes and handles is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

section Concrete
open BeaconcryptCore.Refinement
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

/-- Actual successful native retention stores the complete reached agreement at exactly its returned handle. -/
theorem native_retain (accepted : agreement.ServerAgreement)
    (before after : Native (n := n) (source := source) (P := P)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      ((nativeAmbient (.inr (.retain accepted))).run before)) :
    after.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformServerSdk.liftNative,
    RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore,
    StateT.run] at supported
  by_cases replayed : before.1.server.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = true
  · rw [RegistrationReplaySchedule.consume_replayed accepted _ replayed] at supported
    simp only [map_pure, simulateQ_pure, pure_apply, mem_support_pure_iff] at supported
    have impossible := congrArg (fun result => result.1) supported
    cases RustM.ok.inj impossible
  · have fresh : before.1.server.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = false := by
      simpa only [Bool.not_eq_true] using replayed
    rw [RegistrationReplaySchedule.consume_fresh accepted _ fresh] at supported
    simp only [map_pure, simulateQ_pure, pure_apply, mem_support_pure_iff] at supported
    have identifier := congrArg (fun result => result.1) supported
    have sessions := congrArg (fun result => result.2.1.server.sessions) supported
    change RustM.ok (some handle) = RustM.ok (some before.1.server.sessions.length) at identifier
    have handleEq := Option.some.inj (RustM.ok.inj identifier)
    change after.1.server.sessions = before.1.server.sessions ++ [some (⟨accepted⟩ : peer.ConsumedRegistration)] at sessions
    rw [sessions, handleEq]
    simp

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient

/-- A supported Word retain leaf stores its literal reached agreement in the same full native poststate. -/
theorem symbolic_retain
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (accepted : agreement.ServerAgreement)
    (before after : RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.WordState
      (n := n) (source := source) (P := P) (KemSK := KemSK)) (handle : Nat)
    (supported : (.ok (some handle), after) ∈ support
      (((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup nativeAmbient
        selected pairs publicKey challenge candidate) (.inl (.inr (.retain accepted)))).run before)) :
    after.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    StateT.run, support_map] at supported
  obtain ⟨returned, called, same⟩ := supported
  have replyEq : returned.1 = .ok (some handle) := congrArg Prod.fst same
  have stateEq : returned.2 = after.1 := congrArg (fun result => result.2.1) same
  change (returned.1, returned.2) ∈ _ at called
  rw [replyEq, stateEq] at called
  exact native_retain setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer accepted before.1 after.1 handle called

/-- Actual successful typed Accept jointly returns its original Word/authentication binding and stores exactly that binding's agreement at the returned native handle. -/
theorem typedAccept_stored
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (packet : registration.InitPacket) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.WordState
      (n := n) (source := source) (P := P) (KemSK := KemSK)) (receipts : State)
    (after : RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.ActualState
      (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : (.ok (some handle), after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup nativeAmbient selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) :
    ∃ extended binding, (.ok (some handle), extended) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup nativeAmbient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts)) ∧
      extended.2.retained = receipts.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      after = RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.1 ∧
      after.1.1.server.sessions[handle]? = some (some (⟨binding.accepted⟩ : peer.ConsumedRegistration)) := by
  obtain ⟨extended, oldBinding, called, _oldAppended, _oldHandle, _oldPacket, projected⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedBinding.concrete_supported setup checks wire route representation created credential
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate
      packet handle before receipts after supported
  obtain ⟨binding, appended, handleEq, packetEq, leaf, retained⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_leaf
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup nativeAmbient selected pairs publicKey challenge candidate)
      checks packet handle (before, receipts) extended called
  have stored := symbolic_retain setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate binding.accepted
      leaf extended.1 handle retained
  refine ⟨extended, binding, called, appended, handleEq, packetEq, projected, ?_⟩
  rw [projected]
  exact stored

end Concrete
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.native_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.native_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.symbolic_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.symbolic_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.typedAccept_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.typedAccept_stored
