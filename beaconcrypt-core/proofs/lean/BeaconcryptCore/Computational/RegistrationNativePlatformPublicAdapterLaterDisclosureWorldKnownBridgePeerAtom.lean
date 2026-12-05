-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownTrace
/-! Peer half of the trace bridge from the token invariant (A-FA-17 step V3, R6 for peer handles, modulo the key match).

* `first_accept_entry`: the first-accept scanner of the observer names an Accept entry of the native transcript whose parsed ordinal is the scanned ordinal.
* `candidate_readback`: on the canonical concrete ledger codec, the raw Phase 1 candidate of a parsing raw Init is the candidate of its packet.
* `erased_build`: a successful Build entry of the erased (ledger) transcript is a successful Build entry of the native transcript.
* `peer_atom`: with `TokenInv` and `PeerBridge`, the most-recent install of the key ID of a successful Build of session `s` is atom whenever `s` is the handle of an Accept entry with the selected parsed ordinal whose authenticated PQ key is the challenge key (`keyed`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeSecretWord (Key Word)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)

theorem acceptPublic_entry (session : Nat) (entry : RegistrationNativeInterface.Entry) (raw : Pqxdh.Bytes)
    (found : RegistrationNativePublicObservation.acceptPublic session (RegistrationNativeLedgerHiding.view entry) = some raw) :
    entry = ⟨.inl (.inr (.accept raw)), some session⟩ := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · simp [RegistrationNativeLedgerHiding.view, RegistrationNativePublicObservation.acceptPublic] at found
  · cases command
    case accept raw' =>
      rw [show RegistrationNativeLedgerHiding.view ⟨.inl (.inr (.accept raw')), reply⟩ =
        ⟨.inl (.inr (.accept raw')), reply⟩ from rfl] at found
      cases reply with
      | none => simp [RegistrationNativePublicObservation.acceptPublic] at found
      | some handle =>
        by_cases same : handle = session
        · subst same
          simp only [RegistrationNativePublicObservation.acceptPublic, ite_true, Option.some.injEq] at found
          subst found
          rfl
        · simp [RegistrationNativePublicObservation.acceptPublic, same] at found
    all_goals simp [RegistrationNativeLedgerHiding.view, RegistrationNativePublicObservation.acceptPublic] at found
  · simp [RegistrationNativeLedgerHiding.view, RegistrationNativePublicObservation.acceptPublic] at found

theorem first_from_entry (session : Nat) :
    ∀ (transcript : List RegistrationNativeInterface.Entry) (parsed ordinal : Nat) (raw : Pqxdh.Bytes),
      RegistrationNativePublicObservation.firstFrom canonWire session parsed
        (transcript.map RegistrationNativeLedgerHiding.view) = some (ordinal, raw) →
      ∃ index, AcceptEntry transcript index raw session ∧ ordinal = parsed + parsedCount (transcript.take index) := by
  intro transcript
  induction transcript with
  | nil =>
    intro parsed ordinal raw found
    simp [RegistrationNativePublicObservation.firstFrom] at found
  | cons first rest ih =>
    intro parsed ordinal raw found
    simp only [List.map_cons, RegistrationNativePublicObservation.firstFrom] at found
    cases accepted : RegistrationNativePublicObservation.acceptPublic session (RegistrationNativeLedgerHiding.view first) with
    | some raw' =>
      rw [accepted] at found
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      refine ⟨0, ?_, by simp [parsedCount]⟩
      simp only [AcceptEntry, List.getElem?_cons_zero]
      rw [acceptPublic_entry session first raw' accepted]
    | none =>
      rw [accepted] at found
      obtain ⟨index, entry, same⟩ := ih _ ordinal raw found
      refine ⟨index + 1, ?_, ?_⟩
      · simpa only [AcceptEntry, List.getElem?_cons_succ] using entry
      · rw [same]
        simp only [parsedCount, List.take_succ_cons, List.map_cons, List.countP_cons]
        cases RegistrationNativePublicObservation.parsedPublic canonWire (RegistrationNativeLedgerHiding.view first)
        · simp only [Bool.false_eq_true, ite_false]
          omega
        · simp only [ite_true]
          omega

/-- The observer's first-accept scanner names an Accept entry whose parsed ordinal is the scanned ordinal. -/
theorem first_accept_entry (transcript : List RegistrationNativeInterface.Entry) (session ordinal : Nat) (raw : Pqxdh.Bytes)
    (found : RegistrationNativePublicObservation.firstAccept canonWire session
      (transcript.map RegistrationNativeLedgerHiding.view) = some (ordinal, raw)) :
    ∃ index, AcceptEntry transcript index raw session ∧ parsedCount (transcript.take index) = ordinal := by
  obtain ⟨index, entry, same⟩ := first_from_entry session transcript 0 ordinal raw found
  exact ⟨index, entry, by omega⟩

/-- On the canonical concrete ledger codec, the raw candidate of a parsing raw Init is the candidate of its packet. -/
theorem candidate_readback (raw : Pqxdh.Bytes) (packet : registration.InitPacket)
    (found : RegistrationNativeWire.readInit canonWire raw = some packet) :
    PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonWire) raw =
      some (RegistrationRootInput.candidate packet) := by
  simp [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
    RegistrationNativeWire.ledgerCodec, found, RegistrationRootInput.candidate]

/-- A successful Build entry of the erased transcript is a successful Build entry of the native transcript. -/
theorem erased_build (transcript : List RegistrationNativeInterface.Entry) (session : Nat) (payload : Option Pqxdh.Bytes)
    (response : PqxdhServerRegistrationPublication.Response)
    (member : (⟨.inl (.inr (.build session payload)), some response⟩ : PqxdhDeploymentInterface.Entry) ∈
      transcript.map RegistrationNativeInterface.Entry.erase) :
    BuildEntry transcript session payload response := by
  obtain ⟨entry, inside, erased⟩ := List.mem_map.mp member
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · cases erased
  · cases command
    case build session' payload' =>
      simp only [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at erased
      cases erased
      exact inside
    all_goals simp [RegistrationNativeInterface.Entry.erase, RegistrationNativeInterface.eraseCommand] at erased
  · cases erased

variable {n : Nat}

/-- Peer atom from the token invariant: the most-recent install of the key ID of a successful Build of a session whose Accept entry has the selected parsed ordinal and the challenge key is atom. -/
theorem peer_atom (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (transcript : List RegistrationNativeInterface.Entry)
    {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type} (e : State n mlSource KemSK P) (log : Log n) (w : World n)
    (token : TokenInv selectedAccept publicKey challenge crypto verify transcript e log) (peer : PeerBridge transcript log w)
    (session : Nat) (payload : Option Pqxdh.Bytes) (response : PqxdhServerRegistrationPublication.Response)
    (built : BuildEntry transcript session payload response) (index : Nat) (raw : Pqxdh.Bytes)
    (accepted : AcceptEntry transcript index raw session) (ordinal : parsedCount (transcript.take index) = selectedAccept)
    (keyed : ∀ packet authenticated, RegistrationNativeWire.readInit canonWire raw = some packet →
      Authenticates (n := n) crypto verify packet authenticated →
      RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key = publicKey) :
    ∃ install, log.find? (fun install => decide (install.handle = .peer response.keyId)) = some install ∧
      install ∈ log ∧ install.key.word = .atom := by
  obtain ⟨install, found, mem, handle, -⟩ := peerBridge_find transcript log w peer session payload response built
  obtain ⟨session', payload', response', built', key, good⟩ := token.peers install mem response.keyId handle
  obtain ⟨sameSession, -, -⟩ := peer.single session payload response session' payload' response' built built' key.symm
  subst sameSession
  obtain ⟨ciphertext, packet, parsed, authenticated, auth, atomic⟩ := good index raw accepted
  exact ⟨install, found, mem, (atomic ordinal (keyed packet authenticated parsed auth)).1⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptPublic_entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.acceptPublic_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_from_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_from_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_accept_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.first_accept_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.candidate_readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.candidate_readback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.erased_build' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.erased_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_atom
