-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePosition
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore

/-! Persistent one-use token facts for the actual root-free reference store. A taken token stays absent under further takes and append-only retention. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (State take retain)

/-- Taking a token twice cannot return it twice, including absent and already-consumed handles. -/
theorem take_twice {World : Type} (handle : Nat) (before : State World) :
    take handle (take handle before).2 = (none, (take handle before).2) := by
  cases found : before.sessions[handle]? with
  | none => simp only [take, found]
  | some slot =>
    cases slot with
    | none => simp only [take, found]
    | some ready =>
      have bound : handle < before.sessions.length := by
        exact List.getElem?_eq_some_iff.mp found |>.1
      have setAt : (before.sessions.set handle none)[handle]? = some none := by
        simp [bound]
      simp only [take, found, setAt]

/-- Taking another handle preserves every existing spent slot. -/
theorem take_preserves_spent {World : Type} (spent handle : Nat) (before : State World)
    (wasSpent : before.sessions[spent]? = some none) :
    (take handle before).2.sessions[spent]? = some none := by
  unfold take
  split
  next => exact wasSpent
  next => exact wasSpent
  next ready found =>
    by_cases same : spent = handle
    · subst spent
      have bound : handle < before.sessions.length := by
        exact List.getElem?_eq_some_iff.mp found |>.1
      simp [bound]
    · simpa [List.getElem?_set, same] using wasSpent

/-- Taking changes neither the number of slots nor any unrelated private store field. -/
theorem take_frame {World : Type} (handle : Nat) (before : State World) :
    (take handle before).2.sessions.length = before.sessions.length ∧
    (take handle before).2.control = before.control ∧
    (take handle before).2.pin = before.pin ∧
    (take handle before).2.consumed = before.consumed ∧
    (take handle before).2.world = before.world := by
  unfold take
  split <;> simp

/-- Appending fresh slots cannot restore a slot whose explicit stored value is none. -/
theorem append_preserves_spent (slots extra : List (Option Server)) (spent : Nat)
    (wasSpent : slots[spent]? = some none) :
    (slots ++ extra)[spent]? = some none := by
  have bound : spent < slots.length := by
    exact List.getElem?_eq_some_iff.mp wasSpent |>.1
  simpa only [List.getElem?_append_left bound] using wasSpent

/-- Every successful actual retention keeps all previously spent slots spent. -/
theorem retain_preserves_spent {World : Type} (ready : Server) (before after : State World)
    (reply : Option Nat) (spent : Nat)
    (wasSpent : before.sessions[spent]? = some none)
    (retained : retain ready before = .ok (reply, after)) :
    after.sessions[spent]? = some none := by
  unfold retain at retained
  split at retained
  next => cases retained
  next => cases retained
  next => cases retained; exact wasSpent
  next => cases retained; exact append_preserves_spent _ _ _ wasSpent

/-- A successfully retained token occupies exactly the previously unused append position. -/
theorem retain_fresh_handle {World : Type} (ready : Server) (before after : State World)
    (handle : Nat) (retained : retain ready before = .ok (some handle, after)) :
    handle = before.sessions.length ∧
    after.sessions = before.sessions ++ [some ready] := by
  unfold retain at retained
  split at retained
  next => cases retained
  next => cases retained
  next => cases retained
  next => cases retained; exact ⟨rfl, rfl⟩

/-- Once the actual identifier has yielded a token, the same accepted registration cannot yield another. -/
theorem consume_once (accepted : agreement.ServerAgreement)
    (history after : RegistrationReplaySchedule.State) (token : peer.ConsumedRegistration)
    (consumed : RegistrationReplaySchedule.consume accepted history = .ok (.Some token, after)) :
    RegistrationReplaySchedule.consume accepted after = .ok (.None, after) := by
  cases present : history.contains (absBytes accepted.pending.registration_id.bytes) with
  | true =>
    rw [RegistrationReplaySchedule.consume_replayed _ _ present] at consumed
    cases consumed
  | false =>
    rw [RegistrationReplaySchedule.consume_fresh _ _ present] at consumed
    cases consumed
    apply RegistrationReplaySchedule.consume_replayed
    simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_twice

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_preserves_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_preserves_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_preserves_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_preserves_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_preserves_spent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_fresh_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_fresh_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consume_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consume_once

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_twice excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.take_frame excludes [
  BeaconcryptCore.Computational.RawCtxChainSend.program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.retain_preserves_spent includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.append_preserves_spent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.consume_once includes [
  BeaconcryptCore.Computational.RegistrationReplaySchedule.consume_fresh,
  BeaconcryptCore.Computational.RegistrationReplaySchedule.consume_replayed]
