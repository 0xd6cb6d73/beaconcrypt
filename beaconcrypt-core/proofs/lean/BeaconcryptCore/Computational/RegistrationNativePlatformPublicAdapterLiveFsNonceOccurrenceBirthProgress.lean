-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSendOrigin

/-! The actual birth path preserves its original optional RustM kernel/material result. A root handle initializes the two literal directions and steps only the first; a lineage handle refuses birth, and a known handle returns known material. Hidden birth material therefore originates at the distinguished root, without key-byte injectivity or a caller origin certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)

/-- The actual lineage-handle birth returns the original refusal, without entering a cell step. -/
theorem birth_lineage_run (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (direction : Direction) (index : Nat) :
    simulateQ cellQueries (prepareBirth crypto beacon (.lineage direction index)) = pure none := by
  simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH, simulateQ_pure]

/-- The actual root birth retains the same first material and role-dependent RustM kernel over S2B1/B2S0. -/
theorem birth_root_run (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool) :
    simulateQ cellQueries (prepareBirth crypto beacon .root) = (do
      let material ← cellQueries (.inl (.step .serverToBeacon 0))
      pure (some (postBirth beacon (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0), material))) := by
  simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
    step, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc, pure_bind]

/-- Every full supported non-root birth result is refusal or contains actual known material, regardless of byte aliases. -/
theorem birth_nonroot_material (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (rootHandle : CellService.Handle) (notRoot : rootHandle ≠ .root)
    (result : Option (RustM Kernel × Slot))
    (supported : result ∈ support (simulateQ cellQueries (prepareBirth crypto beacon rootHandle))) :
    result = none ∨ ∃ born material, result = some (born, .known material) := by
  cases rootHandle with
  | root => exact (notRoot rfl).elim
  | lineage direction index =>
    rw [birth_lineage_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    exact Or.inl supported
  | known chain =>
    simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
      step, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, bind_assoc, pure_bind] at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨actual, _, supported⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    exact Or.inr ⟨_, _, supported⟩

/-- Hidden material in the SAME actual full birth result can only originate at the distinguished root handle. -/
theorem birth_hidden_root (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (rootHandle : CellService.Handle) (born : RustM Kernel) (nonce : CtxNonce)
    (supported : some (born, Slot.hidden nonce) ∈ support
      (simulateQ cellQueries (prepareBirth crypto beacon rootHandle))) :
    rootHandle = .root := by
  by_contra notRoot
  rcases birth_nonroot_material crypto beacon rootHandle notRoot (some (born, .hidden nonce)) supported with
    refused | ⟨other, material, known⟩
  · cases refused
  · simp only [Option.some.injEq, Prod.mk.injEq] at known
    cases known.2

/-- The actual fixed cell evaluator returns the complete root birth at the SAME selected-direction/ordinal slot. -/
theorem evaluated_birth_root_run (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool) :
    simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon .root)) =
      pure (some (postBirth beacon (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0),
        slotAt crypto world direction ordinal .serverToBeacon 0)) := by
  rw [birth_root_run]
  simp only [simulateQ_bind, simulateQ_pure, cellQueries, simulateQ_spec_query,
    evaluateCells, QueryImpl.add, cellSource, implementation]
  change (do
    let material ← simulateQ Known.coin (pure (slotAt crypto world direction ordinal .serverToBeacon 0) : ProbComp Slot)
    pure (some (postBirth beacon (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0), material))) = _
  simp only [simulateQ_pure, pure_bind]

/-- Hidden first material in that SAME actual evaluated root birth identifies exactly S2B at position zero. -/
theorem evaluated_birth_hidden_target (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (beacon : Bool)
    (born : RustM Kernel) (nonce : CtxNonce)
    (supported : some (born, Slot.hidden nonce) ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (prepareBirth crypto beacon .root)))) :
    direction = .serverToBeacon ∧ ordinal = 0 := by
  rw [evaluated_birth_root_run] at supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  have same : slotAt crypto world direction ordinal .serverToBeacon 0 = .hidden nonce :=
    (congrArg Prod.snd (Option.some.inj supported)).symm
  have position := hidden_position crypto world direction ordinal .serverToBeacon 0 nonce same
  exact ⟨position.1.symm, position.2.symm⟩

/-- The actual role-selected constructor stores the SAME supplied chains and exact original counters. -/
theorem post_birth_kernel_fields (beacon : Bool) (nextFirst second : ChainH) (kernel : Kernel)
    (born : postBirth beacon nextFirst second = .ok kernel) :
    kernel.send_chain = (if beacon then second else nextFirst) ∧
    kernel.receive_chain = (if beacon then nextFirst else second) ∧
    kernel.control.send_sequence = (if beacon then 0#u64 else 1#u64) ∧
    kernel.control.receive_sequence = (if beacon then 1#u64 else 0#u64) := by
  cases beacon <;> simp_all [postBirth, RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
    ratchet.refined.empty_material_slots, Bind.bind, Aeneas.Std.bind]
  all_goals subst kernel
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every successful kernel in the SAME full root-birth support has the literal role chains and counters. -/
theorem birth_root_kernel_fields (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (kernel : Kernel) (material : Slot)
    (supported : some (RustM.ok kernel, material) ∈ support
      (simulateQ cellQueries (prepareBirth crypto beacon .root))) :
    kernel.send_chain = (if beacon then (.beaconToServer, .lineage 0) else (.serverToBeacon, .lineage 1)) ∧
    kernel.receive_chain = (if beacon then (.serverToBeacon, .lineage 1) else (.beaconToServer, .lineage 0)) ∧
    kernel.control.send_sequence = (if beacon then 0#u64 else 1#u64) ∧
    kernel.control.receive_sequence = (if beacon then 1#u64 else 0#u64) := by
  rw [birth_root_run, mem_support_bind_iff] at supported
  obtain ⟨actual, _, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  have born := (congrArg Prod.fst (Option.some.inj supported)).symm
  exact post_birth_kernel_fields beacon _ _ kernel born

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_nonroot_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_nonroot_material
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_hidden_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_hidden_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_hidden_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_hidden_target

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_birth_kernel_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_birth_kernel_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_kernel_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_kernel_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_run excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_run includes [simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_nonroot_material includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_lineage_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_hidden_root includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_nonroot_material]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_run includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_hidden_target includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_birth_root_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.hidden_position]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_birth_kernel_fields excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_kernel_fields includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.post_birth_kernel_fields]
