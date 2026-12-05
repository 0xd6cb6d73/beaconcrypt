-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptTransition
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame
/-! Actual unsuccessful Accept paths preserve the native Server session roster. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
variable (exposed : Bool)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root exposed

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

omit primitives in
private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : T) : (pure value : StateT T m A) before = pure (value, before) := rfl

/-- A native retain callback that returns no handle leaves the entire prior session roster untouched. -/
theorem native_retain_nohandle (accepted : agreement.ServerAgreement)
    (before after : Native (n := n) (source := source) (P := P)) (reply : RustM (Option Nat))
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (supported : (reply, after) ∈ support ((nativeAmbient (.inr (.retain accepted))).run before)) :
    after.1.server.sessions = before.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, RegistrationNativePlatformServerSdk.liftNative,
    RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore,
    StateT.run] at supported
  by_cases replayed : before.1.server.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = true
  · rw [RegistrationReplaySchedule.consume_replayed accepted _ replayed] at supported
    simp only [map_pure, simulateQ_pure, pure_apply, mem_support_pure_iff] at supported
    exact congrArg (fun result : _ × Native (n := n) (source := source) (P := P) => result.2.1.server.sessions) supported
  · have fresh : before.1.server.consumed.contains (PqxdhRefinement.absBytes accepted.pending.registration_id.bytes) = false := by
      simpa only [Bool.not_eq_true] using replayed
    rw [RegistrationReplaySchedule.consume_fresh accepted _ fresh] at supported
    simp only [map_pure, simulateQ_pure, pure_apply, mem_support_pure_iff] at supported
    exact False.elim (noHandle before.1.server.sessions.length (congrArg Prod.fst supported))


/-- The same non-success frame holds at the actual arbitrary-root model retain leaf. -/
theorem model_retain_nohandle (accepted : agreement.ServerAgreement) (before after : ModelState) (reply : RustM (Option Nat))
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, sampled, same⟩ := called
  have outEq : actual.1 = reply := congrArg Prod.fst same
  have outerState : actual.2 = after.1 := congrArg (fun result => result.2.1) same
  change actual ∈ support ((fun output => (output.1, (output.2, before.1.2))) <$> (nativeAmbient (.inr (.retain accepted))).run before.1.1) at sampled
  obtain ⟨native, reached, same⟩ := mem_support_map_peel _ _ sampled
  have replyEq : native.1 = reply := (congrArg Prod.fst same).symm.trans outEq
  have stateEq : native.2 = after.1.1 := (congrArg (fun result => result.2.1) same).symm.trans (congrArg Prod.fst outerState)
  rcases native with ⟨nativeReply, nativeState⟩
  dsimp only at replyEq stateEq reached
  subst nativeReply
  subst nativeState
  exact native_retain_nohandle setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer accepted before.1.1 after.1.1 reply noHandle reached


/-- Every unsuccessful finish, including a replay refusal at the retain leaf, preserves the Server roster. -/
theorem finish_nohandle (frame : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before after : ModelState) (reply : RustM (Option Nat)) (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord frame)).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  cases frame with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord] at called; obtain ⟨_, same⟩ := called; subst after; rfl
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord] at called; obtain ⟨_, same⟩ := called; subst after; rfl
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase
    case ServerComplete accepted =>
      apply model_retain_nohandle setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed accepted before after reply noHandle
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] using called
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish] at called
    all_goals obtain ⟨_, same⟩ := called; subst after; rfl

/-- The complete begin/finish failure path preserves the original Server roster. -/
theorem begin_finish_nohandle (authenticated : registration.AuthenticatedInit) (before after : ModelState) (reply : RustM (Option Nat))
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>= RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨frame, middle⟩, started, finished⟩ := called
  have same := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.begin_sessions setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed authenticated before (frame, middle) started
  exact (finish_nohandle setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed frame middle after reply noHandle finished).trans same


/-- Authentication, replay checks, reservation and unsuccessful agreement/retention preserve the roster. -/
theorem afterAuthentication_nohandle (authenticated : registration.AuthenticatedInit) (before after : ModelState) (reply : RustM (Option Nat))
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before] at called
  simp only [pure_bind] at called
  split_ifs at called
  · simp at called
    obtain ⟨_, same⟩ := called
    subst after
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨admitted, middle⟩, reserved, continued⟩ := called
    have same := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      .reserve (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) (admitted, middle) trivial reserved
    cases admitted with
    | false =>
      simp at continued
      obtain ⟨_, eq⟩ := continued
      subst after
      exact same
    | true =>
      exact (begin_finish_nohandle setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed authenticated middle after reply noHandle continued).trans same


theorem afterPin_nohandle (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : ModelState) (reply : RustM (Option Nat)) (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin] at called; obtain ⟨_, same⟩ := called; subst after; rfl
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin] at called; obtain ⟨_, same⟩ := called; subst after; rfl
  | ok optional =>
    cases optional with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin] at called; obtain ⟨_, same⟩ := called; subst after; rfl
    | some selectedPin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, mem_support_bind_iff] at called
      obtain ⟨⟨checked, middle⟩, authenticated, continued⟩ := called
      have same := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.authenticate selectedPin packet) before (checked, middle) trivial authenticated
      cases checked with
      | fail error => simp at continued; obtain ⟨_, eq⟩ := continued; subst after; exact same
      | div => simp at continued; obtain ⟨_, eq⟩ := continued; subst after; exact same
      | ok pair =>
        rcases pair with ⟨events, verdict⟩
        cases verdict with
        | Accepted value =>
          exact (afterAuthentication_nohandle setup checks wire route representation created credential view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed value middle after reply noHandle continued).trans same
        | _ => simp at continued; obtain ⟨_, eq⟩ := continued; subst after; exact same

theorem accept_nohandle (packet : registration.InitPacket) (before after : ModelState) (reply : RustM (Option Nat))
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨pin, middle⟩, pinned, continued⟩ := called
  have same := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    .pin before (pin, middle) trivial pinned
  exact (afterPin_nohandle setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet pin middle after reply noHandle continued).trans same


/-- Every actual typed Accept that returns no handle preserves the entire native Server roster. -/
theorem typedAccept_nohandle (packet : registration.InitPacket) (before after : ModelState) (reply : RustM (Option Nat))
    (noHandle : ∀ handle, reply ≠ .ok (some handle))
    (called : (reply, after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    after.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨tickReply, middle⟩, ticked, continued⟩ := called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (fun current => {current with parsedAccepts := current.parsedAccepts + 1}) before,
    mem_support_pure_iff] at ticked
  have same : middle.1.1.1.server.sessions = before.1.1.1.server.sessions :=
    congrArg (fun result : Unit × ModelState => result.2.1.1.1.server.sessions) ticked
  exact (accept_nohandle setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet middle after reply noHandle continued).trans same

#guard_full_output_values typedAccept_nohandle includes [accept_nohandle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify]
#guard_full_output_values accept_nohandle includes [afterPin_nohandle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions]
#guard_full_output_values afterPin_nohandle includes [afterAuthentication_nohandle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions]
#guard_full_output_values afterAuthentication_nohandle includes [begin_finish_nohandle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions]
#guard_full_output_values begin_finish_nohandle includes [finish_nohandle, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.begin_sessions]
#guard_full_output_values finish_nohandle includes [model_retain_nohandle]
#guard_full_output_values model_retain_nohandle includes [native_retain_nohandle]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.native_retain_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.native_retain_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.model_retain_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.model_retain_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.finish_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.finish_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.begin_finish_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.begin_finish_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.afterAuthentication_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.afterAuthentication_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.afterPin_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.afterPin_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.accept_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.accept_nohandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.typedAccept_nohandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFailure.typedAccept_nohandle
