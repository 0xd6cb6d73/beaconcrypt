-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceReceiveQueryCount

/-! Physical sender allowance is summed over actual stored server peers and established Beacon owners. Finite U64 enumeration is proof-only data derived from its original bit-vector carrier; no runtime or caller assumption changes. Concrete updates, startup and the single root-birth allowance remain internal downstream obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (Server)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)

private noncomputable instance allowanceU64Fintype : Fintype Std.U64 := by
  classical
  exact Fintype.ofInjective (fun value : Std.U64 => value.bv) (by
    intro left right same
    cases left
    cases right
    cases same
    rfl)

/-- Only the actual stored peer kernel contributes sender allowance. -/
def peerAllowance {Metadata : Type} (direction : Direction) (ordinal : Nat) :
    Option (RawCtxGenericRoleStorage.Peer Kernel Metadata) → Nat
  | none => 0
  | some peer => sendPotential direction ordinal peer.kernel.send_chain

/-- Inactive owners contribute zero; established owners retain their actual kernel allowance. -/
def phaseAllowance (direction : Direction) (ordinal : Nat) : Phase Kernel → Nat
  | .inactive _ => 0
  | .established _ kernel => sendPotential direction ordinal kernel.send_chain

/-- The physical server allowance covers every original U64 peer handle exactly once. -/
noncomputable def serverAllowance (direction : Direction) (ordinal : Nat) : Option (Server Kernel) → Nat
  | none => 0
  | some server => ∑ keyId : Std.U64, peerAllowance direction ordinal (server.records.server.peers keyId)

/-- The whole physical record allowance retains both server peers and the actual owner table. -/
noncomputable def recordAllowance {n : Nat} (direction : Direction) (ordinal : Nat) (before : RecordState n) : Nat :=
  serverAllowance direction ordinal before.server + (before.owners.map (phaseAllowance direction ordinal)).sum

/-- An actually empty physical table has zero sender allowance. Its emptiness remains to be supplied by real startup. -/
theorem record_allowance_empty {n : Nat} (direction : Direction) (ordinal : Nat)
    (before : RecordState n) (server : before.server = none) (owners : before.owners = []) :
    recordAllowance direction ordinal before = 0 := by
  simp only [recordAllowance, server, owners, serverAllowance, List.map_nil, List.sum_nil, Nat.add_zero]

/-- Local exact storage-field equalities preserve allowance; actual callbacks must supply these fields internally. -/
theorem record_allowance_frame {n : Nat} (direction : Direction) (ordinal : Nat)
    (before after : RecordState n) (server : after.server = before.server) (owners : after.owners = before.owners) :
    recordAllowance direction ordinal after = recordAllowance direction ordinal before := by
  simp only [recordAllowance, server, owners]

private theorem list_allowance_set {A : Type} (value : A → Nat) (before : List A)
    (index : Nat) (old next : A) (charge : Nat) (found : before[index]? = some old)
    (paid : charge + value next ≤ value old) :
    charge + ((before.set index next).map value).sum ≤ (before.map value).sum := by
  induction before generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst old
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ index =>
      simp only [List.getElem?_cons_succ] at found
      have rest := ih index found
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- Updating one actually present physical owner pays only from that owner's entering allowance. -/
theorem phase_allowance_set (direction : Direction) (ordinal : Nat) (before : List (Phase Kernel))
    (index : Nat) (old next : Phase Kernel) (charge : Nat) (found : before[index]? = some old)
    (paid : charge + phaseAllowance direction ordinal next ≤ phaseAllowance direction ordinal old) :
    charge + ((before.set index next).map (phaseAllowance direction ordinal)).sum ≤
      (before.map (phaseAllowance direction ordinal)).sum :=
  list_allowance_set (phaseAllowance direction ordinal) before index old next charge found paid

/-- Updating exactly one physical peer pays from that same peer; every other original handle is retained. -/
theorem peer_allowance_update {Metadata : Type} (direction : Direction) (ordinal : Nat)
    (before : Std.U64 → Option (RawCtxGenericRoleStorage.Peer Kernel Metadata))
    (index : Std.U64) (old next : Option (RawCtxGenericRoleStorage.Peer Kernel Metadata)) (charge : Nat)
    (found : before index = old)
    (paid : charge + peerAllowance direction ordinal next ≤ peerAllowance direction ordinal old) :
    charge + (∑ keyId : Std.U64, peerAllowance direction ordinal (Function.update before index next keyId)) ≤
      ∑ keyId : Std.U64, peerAllowance direction ordinal (before keyId) := by
  classical
  have entering := Finset.sum_erase_add (Finset.univ : Finset Std.U64)
    (fun keyId => peerAllowance direction ordinal (before keyId)) (Finset.mem_univ index)
  have reached := Finset.sum_erase_add (Finset.univ : Finset Std.U64)
    (fun keyId => peerAllowance direction ordinal (Function.update before index next keyId))
    (Finset.mem_univ index)
  have others :
      (∑ keyId ∈ (Finset.univ : Finset Std.U64).erase index,
        peerAllowance direction ordinal (Function.update before index next keyId)) =
      ∑ keyId ∈ (Finset.univ : Finset Std.U64).erase index,
        peerAllowance direction ordinal (before keyId) := by
    apply Finset.sum_congr rfl
    intro keyId member
    have distinct := (Finset.mem_erase.mp member).1
    simp only [Function.update_of_ne distinct]
  simp only [Function.update_self, found] at reached entering
  omega

/-- Whole physical allowance pays the local owner update while retaining the actual server table. -/
theorem record_allowance_owner_set {n : Nat} (direction : Direction) (ordinal : Nat)
    (before : RecordState n) (index : Nat) (old next : Phase Kernel) (charge : Nat)
    (found : before.owners[index]? = some old)
    (paid : charge + phaseAllowance direction ordinal next ≤ phaseAllowance direction ordinal old) :
    charge + recordAllowance direction ordinal {before with owners := before.owners.set index next} ≤
      recordAllowance direction ordinal before := by
  have localPaid := phase_allowance_set direction ordinal before.owners index old next charge found paid
  simp only [recordAllowance]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peerAllowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peerAllowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseAllowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseAllowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverAllowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverAllowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordAllowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordAllowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_allowance_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_allowance_set

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peer_allowance_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peer_allowance_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_owner_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_owner_set

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peerAllowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendPotential]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseAllowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendPotential]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverAllowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peerAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordAllowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_empty includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_allowance_set includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phaseAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peer_allowance_update includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.peerAllowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_owner_set includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_allowance_set]
