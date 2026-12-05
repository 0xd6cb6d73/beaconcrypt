-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerStartup

/-! Native owner phases advance on the same stored handle and list position. These local relations organize the actual callback invariant and add no condition to clients or the final nonce theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeBeaconFrontend (Owner Phase)
variable {source : RegistrationNativeMldsa.Source}

/-- The two fresh variants precede the pending phase, and established/aborted are terminal ranks. -/
def phaseRank : Phase → Nat
  | .fresh | .freshWithCoins _ => 0
  | .initSent _ _ => 1
  | .established _ | .aborted _ => 2

/-- Existing owners retain their private handle and do not move to an earlier phase. -/
def OwnerStep (before after : Owner source) : Prop :=
  after.kemHandle = before.kemHandle ∧ phaseRank before.phase ≤ phaseRank after.phase

/-- Every existing list position has a same-handle forward owner in the actual reached list. -/
def OwnersAdvance (before after : RegistrationNativeBeaconFrontend.State source) : Prop :=
  ∀ (index : Nat) (owner : Owner source), before[index]? = some owner →
    ∃ reached, after[index]? = some reached ∧ OwnerStep owner reached

/-- Retaining an owner is a forward step. -/
theorem owner_step_refl (owner : Owner source) : OwnerStep owner owner := ⟨rfl, Nat.le_refl _⟩

/-- The relation composes at the actual middle owner. -/
theorem owner_step_trans (before middle after : Owner source)
    (first : OwnerStep before middle) (second : OwnerStep middle after) : OwnerStep before after :=
  ⟨second.1.trans first.1, Nat.le_trans first.2 second.2⟩

/-- A callback retaining both fields retains the local forward relation. -/
theorem owner_step_of_fields (before after : Owner source)
    (handle : after.kemHandle = before.kemHandle) (phase : after.phase = before.phase) :
    OwnerStep before after := by
  exact ⟨handle, by rw [phase]⟩

/-- The same actual list is forward from itself. -/
theorem owners_advance_refl (owners : RegistrationNativeBeaconFrontend.State source) : OwnersAdvance owners owners := by
  intro index owner found
  exact ⟨owner, found, owner_step_refl owner⟩

/-- Adaptive list transitions compose through the SAME middle position and owner. -/
theorem owners_advance_trans (before middle after : RegistrationNativeBeaconFrontend.State source)
    (first : OwnersAdvance before middle) (second : OwnersAdvance middle after) : OwnersAdvance before after := by
  intro index owner found
  obtain ⟨mid, midFound, midStep⟩ := first index owner found
  obtain ⟨last, lastFound, lastStep⟩ := second index mid midFound
  exact ⟨last, lastFound, owner_step_trans owner mid last midStep lastStep⟩

/-- The literal empty startup owner list has no old phase obligation. -/
theorem owners_advance_empty (owners : RegistrationNativeBeaconFrontend.State source) : OwnersAdvance [] owners := by
  intro index owner found
  simp at found

/-- Every literal native phase lies at or below the terminal rank. -/
theorem phase_rank_le_two (phase : Phase) : phaseRank phase ≤ 2 := by
  cases phase <;> simp only [phaseRank] <;> decide

/-- A fresh owner may enter any later literal phase while retaining its actual private handle. -/
theorem owner_step_of_fresh_rank (before after : Owner source)
    (fresh : phaseRank before.phase = 0) (handle : after.kemHandle = before.kemHandle) :
    OwnerStep before after := by
  exact ⟨handle, by rw [fresh]; exact Nat.zero_le _⟩

/-- A same-handle forward step from a terminal owner remains terminal. -/
theorem owner_step_terminal_rank (before after : Owner source)
    (terminal : phaseRank before.phase = 2) (step : OwnerStep before after) :
    phaseRank after.phase = 2 := by
  apply Nat.le_antisymm (phase_rank_le_two after.phase)
  simpa only [terminal] using step.2

/-- Once a native owner is terminal it cannot return to the initial pending gate. -/
theorem owner_step_not_pending (before after : Owner source)
    (terminal : phaseRank before.phase = 2) (step : OwnerStep before after)
    (pending : registration.BeaconPending) (coins : PqxdhJointGapDh.ScalarBytes) :
    after.phase ≠ .initSent pending coins := by
  intro equal
  have retained := owner_step_terminal_rank before after terminal step
  rw [equal] at retained
  cases retained

/-- Only the private handle and literal phase rank are relevant to this local lifetime frame. -/
def ownerMarks (owners : RegistrationNativeBeaconFrontend.State source) : List (Nat × Nat) :=
  owners.map (fun owner => (owner.kemHandle, phaseRank owner.phase))

/-- A callback preserving every actual handle/rank marker supplies the forward relation internally. -/
theorem owners_advance_of_marks (before after : RegistrationNativeBeaconFrontend.State source)
    (keeps : ownerMarks after = ownerMarks before) : OwnersAdvance before after := by
  intro index owner found
  have reached : (ownerMarks after)[index]? = some (owner.kemHandle, phaseRank owner.phase) := by
    rw [keeps]
    simp only [ownerMarks, List.getElem?_map, found, Option.map_some]
  simp only [ownerMarks, List.getElem?_map] at reached
  cases actual : after[index]? with
  | none => simp only [actual, Option.map_none] at reached; cases reached
  | some next =>
    simp only [actual, Option.map_some, Option.some.injEq, Prod.mk.injEq] at reached
    exact ⟨next, rfl, reached.1, Nat.le_of_eq reached.2.symm⟩

/-- Forward owners at the head and tail give the actual same-position forward list relation. -/
theorem owners_advance_cons (beforeHead afterHead : Owner source)
    (beforeTail afterTail : RegistrationNativeBeaconFrontend.State source)
    (headStep : OwnerStep beforeHead afterHead) (tailStep : OwnersAdvance beforeTail afterTail) :
    OwnersAdvance (beforeHead :: beforeTail) (afterHead :: afterTail) := by
  intro index owner found
  cases index with
  | zero =>
    have equal : beforeHead = owner := Option.some.inj found
    subst owner
    exact ⟨afterHead, rfl, headStep⟩
  | succ index => exact tailStep index owner found

/-- Actual append-only owner allocation never changes the phase of an existing position. -/
theorem owners_advance_append (before extra : RegistrationNativeBeaconFrontend.State source) :
    OwnersAdvance before (before ++ extra) := by
  induction before with
  | nil => exact owners_advance_empty extra
  | cons head tail ih => exact owners_advance_cons head head tail (tail ++ extra) (owner_step_refl head) ih

/-- Replacing the actual present owner by a same-handle forward owner preserves the whole list relation. -/
theorem owners_advance_set (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (old next : Owner source) (found : owners[index]? = some old) (step : OwnerStep old next) :
    OwnersAdvance owners (owners.set index next) := by
  induction owners generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = old := Option.some.inj found
      subst old
      exact owners_advance_cons head next tail tail step (owners_advance_refl tail)
    | succ index =>
      exact owners_advance_cons head head tail (tail.set index next) (owner_step_refl head) (ih index found)

/-- Actual owner updates of unrelated fields retain the same complete handle/rank marker list. -/
theorem owner_marks_set (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (old next : Owner source) (found : owners[index]? = some old)
    (handle : next.kemHandle = old.kemHandle) (rank : phaseRank next.phase = phaseRank old.phase) :
    ownerMarks (owners.set index next) = ownerMarks owners := by
  induction owners generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = old := Option.some.inj found
      subst old
      change (next.kemHandle, phaseRank next.phase) :: ownerMarks tail =
        (head.kemHandle, phaseRank head.phase) :: ownerMarks tail
      rw [handle, rank]
    | succ index =>
      change (head.kemHandle, phaseRank head.phase) :: ownerMarks (tail.set index next) =
        (head.kemHandle, phaseRank head.phase) :: ownerMarks tail
      rw [ih index found]

/-- The actual optional phase-update expression is forward once its local entered phase is covered. -/
theorem owners_advance_phase_update (owners : RegistrationNativeBeaconFrontend.State source)
    (index : Nat) (phase : Phase)
    (covered : ∀ owner, owners[index]? = some owner → phaseRank owner.phase ≤ phaseRank phase) :
    OwnersAdvance owners (match owners[index]? with
      | none => owners
      | some current => owners.set index { current with phase }) := by
  cases found : owners[index]? with
  | none => exact owners_advance_refl owners
  | some current =>
    exact owners_advance_set owners index current { current with phase } found
      ⟨rfl, covered current found⟩

/-- The actual chronological signing-history update changes no stored handle/phase marker. -/
theorem owner_marks_history_update (owners : RegistrationNativeBeaconFrontend.State source)
    (index : Nat) (entries : PqxdhJointIdentity.History) :
    ownerMarks (match owners[index]? with
      | none => owners
      | some current => owners.set index { current with edHistory := current.edHistory ++ entries }) = ownerMarks owners := by
  cases found : owners[index]? with
  | none => rfl
  | some current =>
    exact owner_marks_set owners index current
      { current with edHistory := current.edHistory ++ entries } found rfl rfl

/-- Actual signing receipts therefore preserve the local forward owner lifetime. -/
theorem owners_advance_history_update (owners : RegistrationNativeBeaconFrontend.State source)
    (index : Nat) (entries : PqxdhJointIdentity.History) :
    OwnersAdvance owners (match owners[index]? with
      | none => owners
      | some current => owners.set index { current with edHistory := current.edHistory ++ entries }) :=
  owners_advance_of_marks _ _ (owner_marks_history_update owners index entries)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseRank

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnerStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnerStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnersAdvance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnersAdvance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_of_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_of_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_rank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_rank_le_two

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_of_fresh_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_of_fresh_rank

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_terminal_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_terminal_rank

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_not_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_not_pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerMarks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerMarks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_of_marks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_of_marks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_cons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_set

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_set

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_phase_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_phase_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_history_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_history_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_history_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_history_update

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnerStep excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnersAdvance excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerMarks includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseRank]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_trans includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_terminal_rank includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_rank_le_two]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_not_pending includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_terminal_rank]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_append includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_cons,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_empty,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_set includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_cons,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_refl,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_step_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_phase_update includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_set,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_history_update includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_history_update includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owners_advance_of_marks,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_history_update]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseRank excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_marks_set excludes [simulateQ]
