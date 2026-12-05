-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAtomEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord
/-! The same actual completed Server Frame and receipt append identify the retained Binding atom. Only literal source callbacks and private receipt erasure are used, without key/root equality-based matching. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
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
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root true





local notation "ReceiptState" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "RetainedState" => ModelState × ReceiptState
local notation "retainedService" => RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation modelService

private theorem retained_program_support {Value : Type} (work : OracleComp WordSpec Value)
    (before : RetainedState) (result : Value × RetainedState)
    (called : result ∈ support ((simulateQ retainedService work).run before)) :
    (result.1, result.2.1) ∈ support ((simulateQ modelService work).run before.1) := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase modelService work before, support_map]
  exact ⟨result, called, rfl⟩


/-- The particular same-run appended Binding carries the matching completed atom; receipt-prefix cancellation identifies it structurally. -/
theorem begin_retained_atom (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (handle : Nat) (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (before after : RetainedState)
    (stored : before.2.context = some ⟨packet, authenticated⟩)
    (appended : after.2.retained = before.2.retained ++ [binding])
    (unused : before.1.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey binding.context.authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok (some handle), after) ∈ support ((simulateQ retainedService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    binding.root.word = .atom := by
  obtain ⟨actual, frame, middle, history, _handleEq, contextEq, wordEq, finished, beginSource⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord.begin_retained_word
      setup checks nativeAmbient selected pairs publicKey challenge candidate true root
      authenticated ⟨packet, authenticated⟩ handle before after stored called
  have sameBinding : actual = binding := by
    simpa only [List.append_cancel_left_eq, List.cons.injEq, and_true] using history.symm.trans appended
  subst actual
  have key : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey := by
    simpa only [contextEq] using matching
  rcases frame with ⟨skeleton, word⟩
  cases finished
  exact wordEq.trans (begin_atom setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    authenticated word binding.accepted before.1 middle.1 unused key
    (retained_program_support setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      _ before (RustM.ok (⟨.ServerComplete binding.accepted, word⟩ : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame), middle) beginSource))


private theorem retained_query_phase (query : (WordSpec).Domain)
    (absent : ¬ RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter (KemSK := KemSK) query)
    (before : RetainedState) (result : (WordSpec).Range query × RetainedState)
    (called : result ∈ support ((retainedService query).run before)) :
    result.2.1.1.2.1.2 = before.1.1.2.1.2 :=
  model_source_query_phase setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    query absent before.1 (result.1, result.2.1)
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported modelService query before result called).1


private theorem receipt_quiet (query : (WordSpec).Domain)
    (quiet : ∀ reply receipts, RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step query reply receipts = receipts)
    (before : RetainedState) (result : (WordSpec).Range query × RetainedState)
    (called : result ∈ support ((retainedService query).run before)) :
    result.2.2 = before.2 :=
  (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported modelService query before result called).2.trans
    (quiet result.1 before.2)


private theorem afterAuthentication_atom (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (handle : Nat) (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (before after : RetainedState)
    (stored : before.2.context = some ⟨packet, authenticated⟩)
    (appended : after.2.retained = before.2.retained ++ [binding])
    (unused : before.1.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey binding.context.authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok (some handle), after) ∈ support ((simulateQ retainedService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    binding.root.word = .atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨opened, getSource, continued⟩ := called
  have records := receipt_quiet setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    (.inl (.inl .get)) (fun _ _ => rfl) before opened getSource
  have openedUnused : opened.2.1.1.2.1.2 = none :=
    (retained_query_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (.inl (.inl .get)) (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter])
      before opened getSource).trans unused
  split_ifs at continued with replayed
  · simp [simulateQ_pure, StateT.run_pure] at continued
  · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨reserved, reserveSource, rest⟩ := continued
    have still := receipt_quiet setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (.inl (.inr .reserve)) (fun _ _ => rfl) opened.2 reserved reserveSource
    have reservedUnused : reserved.2.1.1.2.1.2 = none :=
      (retained_query_phase setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
        (.inl (.inr .reserve)) (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter])
        opened.2 reserved reserveSource).trans openedUnused
    split_ifs at rest with allowed
    · exact begin_retained_atom setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
        packet authenticated handle binding reserved.2 after
        (by simpa only [still, records] using stored)
        (by simpa only [still, records] using appended) reservedUnused matching rest
    · simp [simulateQ_pure, StateT.run_pure] at rest


attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain

private theorem afterPin_atom (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (handle : Nat)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding) (before after : RetainedState)
    (appended : after.2.retained = before.2.retained ++ [binding])
    (unused : before.1.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey binding.context.authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok (some handle), after) ∈ support ((simulateQ retainedService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    binding.root.word = .atom := by
  cases pin with
  | fail error => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure, StateT.run_pure] at called
  | div => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure, StateT.run_pure] at called
  | ok optional =>
    cases optional with
    | none => simp [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_pure, StateT.run_pure] at called
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
      obtain ⟨checked, authSource, continued⟩ := called
      have checkedUnused : checked.2.1.1.2.1.2 = none :=
        (retained_query_phase setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
          (.inl (.inr (.authenticate pin packet)))
          (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter])
          before checked authSource).trans unused
      have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported modelService
        (.inl (.inr (.authenticate pin packet))) before checked authSource).2
      rcases checked with ⟨reply, middle⟩
      cases reply with
      | fail error => simp [simulateQ_pure, StateT.run_pure] at continued
      | div => simp [simulateQ_pure, StateT.run_pure] at continued
      | ok value =>
        rcases value with ⟨events, outcome⟩
        cases outcome with
        | Rejected | HashRequested _ | Ed25519VerificationRequested _ => simp [simulateQ_pure, StateT.run_pure] at continued
        | Accepted authenticated =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step] at recorded
          have stored : middle.2.context = some ⟨packet, authenticated⟩ :=
            congrArg (fun receipts : ReceiptState => receipts.context) recorded
          have history := congrArg (fun receipts : ReceiptState => receipts.retained) recorded
          exact afterAuthentication_atom setup checks wire route representation created credential view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
            packet authenticated handle binding middle after stored
            (by simpa only [history] using appended) checkedUnused matching continued


private theorem accept_atom (packet : registration.InitPacket) (handle : Nat)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding) (before after : RetainedState)
    (appended : after.2.retained = before.2.retained ++ [binding])
    (unused : before.1.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey binding.context.authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok (some handle), after) ∈ support ((simulateQ retainedService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    binding.root.word = .atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨pinned, pinSource, continued⟩ := called
  have records := receipt_quiet setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    (.inl (.inr .pin)) (fun _ _ => rfl) before pinned pinSource
  exact afterPin_atom setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    packet pinned.1 handle binding pinned.2 after (by simpa only [records] using appended)
    ((retained_query_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (.inl (.inr .pin)) (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter])
      before pinned pinSource).trans unused) matching continued


attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept

/-- The exact same-run typed Accept Binding has an atom at the first matching selected getter; all context and prefix phase facts are derived from its source callbacks. -/
theorem typedAccept_binding_atom (packet : registration.InitPacket) (handle : Nat)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding) (before after : RetainedState)
    (appended : after.2.retained = before.2.retained ++ [binding])
    (unused : before.1.1.2.1.2 = none)
    (matching : RegistrationRootInput.pqKey binding.context.authenticated.registration.beacon_pq_public_key = publicKey)
    (called : (.ok (some handle), after) ∈ support ((simulateQ retainedService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    binding.root.word = .atom := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨unitReply, latest⟩, ⟨⟨current, middle⟩, read, wrote⟩, continued⟩ := called
  have records := receipt_quiet setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    (.inl (.inl .get)) (fun _ _ => rfl) before (current, middle) read
  have still := receipt_quiet setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    (.inl (.inl (.put { current with parsedAccepts := current.parsedAccepts + 1 }))) (fun _ _ => rfl)
    middle (unitReply, latest) wrote
  have readUnused : middle.1.1.2.1.2 = none :=
    (retained_query_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (.inl (.inl .get)) (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter])
      before (current, middle) read).trans unused
  have writeUnused : latest.1.1.2.1.2 = none :=
    (retained_query_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (.inl (.inl (.put { current with parsedAccepts := current.parsedAccepts + 1 })))
      (by simp [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.Getter])
      middle (unitReply, latest) wrote).trans readUnused
  have receipts : latest.2 = before.2 := still.trans records
  exact accept_atom setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    packet handle binding latest after (by simpa only [receipts] using appended) writeUnused matching continued


/-- Actual successful typed Accept derives its own exact appended Binding; matching-key atom provenance is conditional only on that same Binding's recorded authenticated key. -/
theorem typedAccept_atom (packet : registration.InitPacket) (handle : Nat) (before after : RetainedState)
    (unused : before.1.1.2.1.2 = none)
    (called : (.ok (some handle), after) ∈ support ((simulateQ retainedService
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    ∃ binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding,
      after.2.retained = before.2.retained ++ [binding] ∧ binding.handle = handle ∧ binding.context.packet = packet ∧
      (RegistrationRootInput.pqKey binding.context.authenticated.registration.beacon_pq_public_key = publicKey →
        binding.root.word = .atom) := by
  obtain ⟨binding, appended, returned, literal⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_supported modelService checks packet handle before after called
  exact ⟨binding, appended, returned, literal, fun matching =>
    typedAccept_binding_atom setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      packet handle binding before after appended unused matching called⟩

#guard_full_output_values begin_retained_atom includes [
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBindingWord.begin_retained_word,
  begin_atom, RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase]
#guard_full_output_values typedAccept_binding_atom includes [begin_retained_atom, model_source_query_phase,
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values typedAccept_atom includes [typedAccept_binding_atom,
  RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.typedAccept_supported]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.accept]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.accept includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
  RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation includes [
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.begin_retained_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.begin_retained_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_binding_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_binding_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_atom
