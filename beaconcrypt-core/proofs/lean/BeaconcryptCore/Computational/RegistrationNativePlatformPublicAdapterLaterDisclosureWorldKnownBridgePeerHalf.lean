-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeAuth
/-! Peer half of the trace bridge at the transcript level (A-FA-17 step V3, R6 for peer handles, modulo the bundle alignment R3).

`peer_half`: if the observer's first-accept scanner names session `s` at the selected ordinal and a peer handle designates `(s, k)`, then, given the token invariant, the peer invariant and the bundle alignment of owner `k` (its published PQ key is the challenge key), the most-recent install of that peer handle is atom. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World)

variable {n : Nat}

/-- Peer half of the bridge modulo the bundle alignment of the designated owner. -/
theorem peer_half (selectedAccept : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (transcript : List RegistrationNativeInterface.Entry)
    {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type} (e : State n mlSource KemSK P) (log : Log n) (w : World n)
    (token : TokenInv selectedAccept publicKey challenge crypto verify transcript e log)
    (peer : PeerBridge transcript log w) (serverKid : U64) (session k : Nat) (raw : Pqxdh.Bytes)
    (scanned : RegistrationNativePublicObservation.firstAccept canonWire session
      (transcript.map RegistrationNativeLedgerHiding.view) = some (selectedAccept, raw))
    (keyId : U64)
    (designated : PqxdhDeploymentTranscript.designate crypto (RegistrationNativeWire.ledgerCodec canonWire) serverKid
      (transcript.map RegistrationNativeInterface.Entry.erase) (.peer keyId) = some (session, k))
    (aligned : ∀ published pqKey, ((PqxdhDeploymentTranscript.bundleOf (transcript.map RegistrationNativeInterface.Entry.erase)
        k).bind (PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonWire))) = some published →
      PqxdhDeploymentTranscript.publishedPq published = some pqKey → pqKey = publicKey) :
    ∃ install, log.find? (fun install => decide (install.handle = .peer keyId)) = some install ∧
      install ∈ log ∧ install.key.word = .atom := by
  obtain ⟨response, raw', accepted, keys, linked, rawFound, candidate, verified, -, publishes⟩ :=
    PqxdhDeploymentTranscript.designate_peer crypto _ serverKid keyId _ session k designated
  obtain ⟨key, payload, member⟩ := linkOf_build _ keyId (session, response) linked
  have built := erased_build transcript session payload response member
  have sameRaw : raw' = raw := by
    have payloadScan := RegistrationNativePublicObservation.first_payload canonWire session 0
      (transcript.map RegistrationNativeLedgerHiding.view)
    rw [RegistrationNativePublicObservation.acceptOf_public] at payloadScan
    unfold RegistrationNativePublicObservation.firstAccept at scanned
    rw [scanned, rawFound] at payloadScan
    simp only [Option.map_some, Option.some.injEq] at payloadScan
    exact payloadScan.symm
  subst sameRaw
  obtain ⟨index, accepting, ordinal⟩ := first_accept_entry transcript session selectedAccept raw' scanned
  obtain ⟨published, bundled, -, publishedKey⟩ := publishes
  have matching : keys.2.pqKey = publicKey := aligned published keys.2.pqKey bundled publishedKey
  obtain ⟨install, found, mem, atom⟩ := peer_atom selectedAccept publicKey challenge crypto verify transcript e log w token peer
    session payload response built index raw' accepting ordinal
    (keyed_of_accepted crypto verify raw' accepted keys candidate verified publicKey matching)
  simp only at key
  rw [key] at found
  exact ⟨install, found, mem, atom⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.peer_half
