-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBuildMethodAllowance

/-! One shared Beacon credit remains until an owner with the selected private provider handle is terminal. An actual forward owner transition keeps that terminal witness forever; distinct allocated handles rule out a second pending owner with that handle. The real pre-authentication abort spends this credit on its same returned owner list. Root-origin/payment and whole-controller joins remain separate internal obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type} {base : OracleSpec I}

/-- The selected private handle has one total lifetime credit, independent of how many public owners or calls exist. -/
noncomputable def beaconOwnerCredit (selected : Nat) (owners : RegistrationNativeBeaconFrontend.State source) : Nat := by
  classical
  exact if ∃ (index : Nat) (owner : Owner source), owners[index]? = some owner ∧ owner.kemHandle = selected ∧ phaseRank owner.phase = 2 then 0 else 1

/-- The shared credit never exceeds one. -/
theorem beacon_owner_credit_le_one (selected : Nat) (owners : RegistrationNativeBeaconFrontend.State source) :
    beaconOwnerCredit selected owners ≤ 1 := by
  classical
  unfold beaconOwnerCredit
  split <;> decide

/-- A terminal same-handle witness is exactly the spent-credit condition. -/
theorem beacon_owner_credit_zero (selected : Nat) (owners : RegistrationNativeBeaconFrontend.State source) :
    beaconOwnerCredit selected owners = 0 ↔
      ∃ (index : Nat) (owner : Owner source), owners[index]? = some owner ∧ owner.kemHandle = selected ∧ phaseRank owner.phase = 2 := by
  classical
  by_cases spent : ∃ (index : Nat) (owner : Owner source), owners[index]? = some owner ∧ owner.kemHandle = selected ∧ phaseRank owner.phase = 2 <;>
    simp [beaconOwnerCredit, spent]

/-- The actual empty startup owner list supplies the single credit without an allocated-owner promise. -/
theorem beacon_owner_credit_empty (selected : Nat) :
    beaconOwnerCredit selected ([] : RegistrationNativeBeaconFrontend.State source) = 1 := by
  classical
  simp [beaconOwnerCredit]

/-- Existing same-handle forward owners make the shared credit nonreplenishable. -/
theorem beacon_owner_credit_advance (selected : Nat) (before after : RegistrationNativeBeaconFrontend.State source)
    (advance : OwnersAdvance before after) : beaconOwnerCredit selected after ≤ beaconOwnerCredit selected before := by
  classical
  by_cases spent : ∃ (index : Nat) (owner : Owner source), before[index]? = some owner ∧ owner.kemHandle = selected ∧ phaseRank owner.phase = 2
  · obtain ⟨index, owner, found, handle, terminal⟩ := spent
    obtain ⟨reached, reachedAt, step⟩ := advance index owner found
    have afterSpent : beaconOwnerCredit selected after = 0 := (beacon_owner_credit_zero selected after).mpr
      ⟨index, reached, reachedAt, step.1.trans handle, owner_step_terminal_rank owner reached terminal step⟩
    rw [afterSpent, (beacon_owner_credit_zero selected before).mpr ⟨index, owner, found, handle, terminal⟩]
  · simpa only [beaconOwnerCredit, ite_eq_right spent] using beacon_owner_credit_le_one selected after

private theorem unique_handle_member (owners : RegistrationNativeBeaconFrontend.State source)
    (distinct : (owners.map Owner.kemHandle).Nodup) (left right : Owner source)
    (leftMember : left ∈ owners) (rightMember : right ∈ owners) (same : right.kemHandle = left.kemHandle) : left = right := by
  induction owners with
  | nil => simp at leftMember
  | cons head tail ih =>
    have rest : head.kemHandle ∉ tail.map Owner.kemHandle ∧ (tail.map Owner.kemHandle).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using distinct
    simp only [List.mem_cons] at leftMember rightMember
    rcases leftMember with rfl | leftMember
    · rcases rightMember with rfl | rightMember
      · rfl
      · exact False.elim (rest.1 (List.mem_map.mpr ⟨right, rightMember, same⟩))
    · rcases rightMember with rfl | rightMember
      · exact False.elim (rest.1 (List.mem_map.mpr ⟨left, leftMember, same.symm⟩))
      · exact ih rest.2 leftMember rightMember

/-- The existing actual owner-handle invariant identifies same-handle stored owners, without byte injectivity. -/
theorem owner_handles_same_owner (owners : RegistrationNativeBeaconFrontend.State source) (poolLength : Nat)
    (held : OwnerHandles owners poolLength) (left right : Owner source)
    (leftMember : left ∈ owners) (rightMember : right ∈ owners) (same : right.kemHandle = left.kemHandle) : left = right :=
  unique_handle_member owners held.1 left right leftMember rightMember same

/-- A real nonterminal selected-handle owner requires the one shared credit, not a budget for each owner. -/
theorem beacon_owner_credit_pending (selected : Nat) (owners : RegistrationNativeBeaconFrontend.State source) (poolLength index : Nat)
    (held : OwnerHandles owners poolLength) (owner : Owner source) (found : owners[index]? = some owner)
    (handle : owner.kemHandle = selected) (pending : phaseRank owner.phase < 2) : beaconOwnerCredit selected owners = 1 := by
  classical
  have notSpent : ¬ ∃ (oldIndex : Nat) (old : Owner source), owners[oldIndex]? = some old ∧ old.kemHandle = selected ∧ phaseRank old.phase = 2 := by
    rintro ⟨oldIndex, old, oldAt, oldHandle, terminal⟩
    have equal := owner_handles_same_owner owners poolLength held owner old (List.mem_of_getElem? found)
      (List.mem_of_getElem? oldAt) (oldHandle.trans handle.symm)
    rw [← equal] at terminal
    omega
  simp only [beaconOwnerCredit, ite_eq_right notSpent]

/-- The actual normal active Finish prefix stores the same selected owner as aborted before later callbacks, on every result other than the `.finished (.ok none)` of a pre-verification rejection (which writes the pending phase back and so keeps the credit). -/
theorem prepare_active_beacon_credit_spent (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (found : owners[index]? = some owner) (handle : owner.kemHandle = selected)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareActive setup index owner oneTime pending aborted packet owners environment before))
    (notRejected : result.1.1.1 ≠ .finished (.ok none)) :
    beaconOwnerCredit selected result.1.1.2 = 0 := by
  apply (beacon_owner_credit_zero selected result.1.1.2).mpr
  rcases prepareActive_at setup index owner oneTime pending aborted packet owners environment before found result supported
    with stored | ⟨rejected, _⟩
  · exact ⟨index, {owner with phase := .aborted aborted}, stored, handle, rfl⟩
  · exact False.elim (notRejected rejected)

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- Arbitrary actual Word work cannot replenish the selected Beacon lifetime credit. -/
theorem word_program_beacon_birth_remaining
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before)) :
    beaconOwnerCredit cfg.selected result.2.1.1.beacons ≤ beaconOwnerCredit cfg.selected before.1.1.beacons :=
  beacon_owner_credit_advance cfg.selected before.1.1.beacons result.2.1.1.beacons
    (word_program_owner_forward cfg rootIndex target work before result supported)

/-- Whole-result forward compilation retains that same actual Word credit inequality and the real counter. -/
theorem compiled_word_beacon_birth_remaining
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec CellService.Handle
      (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (counter : Nat) (result : (A × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before))).run counter)) :
    beaconOwnerCredit cfg.selected result.1.2.1.1.beacons ≤ beaconOwnerCredit cfg.selected before.1.1.beacons :=
  word_program_beacon_birth_remaining cfg rootIndex target work before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconOwnerCredit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconOwnerCredit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconOwnerCredit excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_le_one

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_le_one excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_zero excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_empty

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_empty excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_advance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_advance excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_same_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_same_owner

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_same_owner excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_pending

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_pending excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_active_beacon_credit_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_active_beacon_credit_spent

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepare_active_beacon_credit_spent includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.prepareActive_at]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_beacon_birth_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_beacon_birth_remaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_beacon_birth_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_owner_forward, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_owner_credit_advance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_beacon_birth_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_beacon_birth_remaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_beacon_birth_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_program_beacon_birth_remaining, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support]
