-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative
/-! Source-supported Accept chronology preserves the original Server roster until the literal retain leaf. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame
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

theorem begin_sessions (authenticated : registration.AuthenticatedInit) (before : ModelState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before] at called
  simp only [pure_bind] at called
  split at called
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    exact congrArg (fun result : _ × ModelState => result.2.1.1.1.server.sessions) called
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.agreement_program_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      _ (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) result called


attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin RegistrationNativePlatformOrdinaryExperiment.canonicalWire

/-- Pin, authentication and reservation are the only Current operations before retention. -/
def PreRetain : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain → Prop
  | .pin | .authenticate _ _ | .reserve => True
  | _ => False

theorem current_sessions (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain)
    (before : ModelState) (result : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Range query × ModelState)
    (allowed : PreRetain (E := E) query) (called : result ∈ support ((modelService (.inl (.inr query))).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, sampled, same⟩ := called
  cases same
  change actual ∈ support ((fun output => (output.1, (output.2, before.1.2))) <$> (nativeAmbient (.inr query)).run before.1.1) at sampled
  obtain ⟨native, reached, same⟩ := mem_support_map_peel _ _ sampled
  cases same
  cases query with
  | pin =>
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.pin_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer before.1.1 native reached
  | authenticate pin packet =>
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.authenticate_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer pin packet before.1.1 native reached
  | reserve =>
    exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.reserve_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer before.1.1 native reached
  | _ => exact False.elim allowed


/-- A successful finish is exactly the reached native retain leaf. -/
theorem finish_leaf (frame : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord frame)).run before)) :
    ∃ accepted, (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run before) := by
  cases frame with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord] at called
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord] at called
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase
    case ServerComplete accepted =>
      exact ⟨accepted, by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] using called⟩
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish] at called

/-- Successful begin/finish reaches the literal retain leaf with the original native roster. -/
theorem begin_finish_leaf (authenticated : registration.AuthenticatedInit) (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>= RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    ∃ accepted leaf, leaf.1.1.1.server.sessions = before.1.1.1.server.sessions ∧
      (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run leaf) := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨frame, leaf⟩, started, finished⟩ := called
  have same := begin_sessions setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    authenticated before (frame, leaf) started
  obtain ⟨accepted, retained⟩ := finish_leaf setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed frame leaf after handle finished
  exact ⟨accepted, leaf, same, retained⟩


/-- Replay checks and reservation keep the initial roster until a successful retain leaf. -/
theorem afterAuthentication_leaf (authenticated : registration.AuthenticatedInit) (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    ∃ accepted leaf, leaf.1.1.1.server.sessions = before.1.1.1.server.sessions ∧
      (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run leaf) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before] at called
  simp only [pure_bind] at called
  split_ifs at called
  · simp at called
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨⟨admitted, middle⟩, reserved, continued⟩ := called
    have same := current_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      .reserve (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) (admitted, middle) trivial reserved
    cases admitted with
    | false => simp at continued
    | true =>
      obtain ⟨accepted, leaf, roster, retained⟩ := begin_finish_leaf setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed authenticated middle after handle continued
      exact ⟨accepted, leaf, roster.trans same, retained⟩


/-- Authentication reaches the same roster at its successful retain leaf. -/
theorem afterPin_leaf (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    ∃ accepted leaf, leaf.1.1.1.server.sessions = before.1.1.1.server.sessions ∧
      (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run leaf) := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin] at called
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin] at called
  | ok optional =>
    cases optional with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin] at called
    | some selectedPin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, mem_support_bind_iff] at called
      obtain ⟨⟨checked, middle⟩, authenticated, continued⟩ := called
      have same := current_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.authenticate selectedPin packet) before (checked, middle) trivial authenticated
      cases checked with
      | fail error => simp at continued
      | div => simp at continued
      | ok pair =>
        rcases pair with ⟨events, verdict⟩
        cases verdict with
        | Accepted value =>
          obtain ⟨accepted, leaf, roster, retained⟩ := afterAuthentication_leaf setup checks wire route representation created credential view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed value middle after handle continued
          exact ⟨accepted, leaf, roster.trans same, retained⟩
        | _ => simp at continued

/-- Actual pin selection preserves the original roster until successful native retention. -/
theorem accept_leaf (packet : registration.InitPacket) (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    ∃ accepted leaf, leaf.1.1.1.server.sessions = before.1.1.1.server.sessions ∧
      (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run leaf) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨pin, middle⟩, pinned, continued⟩ := called
  have same := current_sessions setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    .pin before (pin, middle) trivial pinned
  obtain ⟨accepted, leaf, roster, retained⟩ := afterPin_leaf setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet pin middle after handle continued
  exact ⟨accepted, leaf, roster.trans same, retained⟩


/-- A successful actual typed Accept reaches its native retain leaf with exactly the incoming Server roster. -/
theorem typedAccept_leaf (packet : registration.InitPacket) (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ accepted leaf, leaf.1.1.1.server.sessions = before.1.1.1.server.sessions ∧
      (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run leaf) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨reply, middle⟩, ticked, continued⟩ := called
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (fun current => {current with parsedAccepts := current.parsedAccepts + 1}) before,
    mem_support_pure_iff] at ticked
  have same : middle.1.1.1.server.sessions = before.1.1.1.server.sessions :=
    congrArg (fun result : Unit × ModelState => result.2.1.1.1.server.sessions) ticked
  obtain ⟨accepted, leaf, roster, retained⟩ := accept_leaf setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed packet middle after handle continued
  exact ⟨accepted, leaf, roster.trans same, retained⟩


/-- A supported actual model retain stores its reached agreement in the exact returned native session slot. -/
theorem retain_slot (accepted : agreement.ServerAgreement) (before after : ModelState) (handle : Nat)
    (called : (.ok (some handle), after) ∈ support ((modelService (.inl (.inr (.retain accepted)))).run before)) :
    after.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run, support_map, Set.mem_image] at called
  obtain ⟨actual, sampled, same⟩ := called
  have outEq : actual.1 = .ok (some handle) := congrArg Prod.fst same
  have outerState : actual.2 = after.1 := congrArg (fun result => result.2.1) same
  change actual ∈ support ((fun output => (output.1, (output.2, before.1.2))) <$> (nativeAmbient (.inr (.retain accepted))).run before.1.1) at sampled
  obtain ⟨native, reached, same⟩ := mem_support_map_peel _ _ sampled
  have replyEq : native.1 = .ok (some handle) := (congrArg Prod.fst same).symm.trans outEq
  have stateEq : native.2 = after.1.1 := (congrArg (fun result => result.2.1) same).symm.trans (congrArg Prod.fst outerState)
  rcases native with ⟨nativeReply, nativeState⟩
  dsimp only at replyEq stateEq reached
  subst nativeReply
  subst nativeState
  exact RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.native_retain setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer accepted before.1.1 after.1.1 handle reached

#guard_full_output_values typedAccept_leaf includes [accept_leaf, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify]
#guard_full_output_values accept_leaf includes [afterPin_leaf, current_sessions]
#guard_full_output_values afterPin_leaf includes [afterAuthentication_leaf, current_sessions]
#guard_full_output_values afterAuthentication_leaf includes [begin_finish_leaf, current_sessions, RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get]
#guard_full_output_values begin_finish_leaf includes [begin_sessions, finish_leaf]
#guard_full_output_values begin_sessions includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAgreementFrame.agreement_program_sessions]
#guard_full_output_values current_sessions includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.pin_sessions, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.authenticate_sessions, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelFrame.reserve_sessions]
#guard_full_output_values retain_slot includes [RegistrationNativePlatformPublicAdapterArchivalWordRetainedNative.native_retain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.PreRetain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.PreRetain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.begin_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.begin_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.current_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.finish_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.finish_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.begin_finish_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.begin_finish_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.afterAuthentication_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.afterAuthentication_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.afterPin_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.afterPin_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.accept_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.accept_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.typedAccept_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.typedAccept_leaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.retain_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelAcceptFrame.retain_slot
