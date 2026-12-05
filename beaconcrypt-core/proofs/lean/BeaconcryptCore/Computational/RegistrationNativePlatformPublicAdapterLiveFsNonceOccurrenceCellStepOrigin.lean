-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSendPotential

/-! The actual fixed-cell interpreter determines a lineage step's same next chain and selected-or-known material. Outside the selected direction and ordinal, the material is known even when bytes alias. Full original interpreter results and the reached component state remain in scope; no private charging state is asserted unchanged and no physical or final caller invariant is supplied. -/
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

/-- The fixed evaluator returns the actual next lineage and material at the SAME queried position. -/
theorem evaluated_lineage_step_run (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat) :
    simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (step (lineage, .lineage index))) =
      pure ((lineage, .lineage (index + 1)), slotAt crypto world direction ordinal lineage index) := by
  simp only [step, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, cellQueries,
    evaluateCells, QueryImpl.add, cellSource, implementation]
  change (do
    let material ← simulateQ Known.coin (pure (slotAt crypto world direction ordinal lineage index) : ProbComp Slot)
    pure ((lineage, RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage (index + 1)), material)) = _
  simp only [simulateQ_pure, pure_bind]

/-- Outside the selected position, the actual slot is a known-material constructor, without a byte inequality. -/
theorem slot_known_outside (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (outside : lineage ≠ direction ∨ index ≠ ordinal) :
    ∃ material, slotAt crypto world direction ordinal lineage index = .known material := by
  cases observed : slotAt crypto world direction ordinal lineage index with
  | known material => exact ⟨material, rfl⟩
  | hidden nonce =>
    have position := hidden_position crypto world direction ordinal lineage index nonce observed
    rcases outside with different | different
    · exact (different position.1).elim
    · exact (different position.2).elim

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual evaluated derive keeps its complete reached State while returning the literal next chain/material. -/
theorem evaluated_record_derive_lineage_reply (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (before : State n source P KemSK) (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.derive (lineage, .lineage index)).run before))) :
    result.1 = ((lineage, .lineage (index + 1)), slotAt crypto world direction ordinal lineage index) := by
  simp only [Component.Records.derive, StateT.run, simulateQ_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  rw [evaluated_lineage_step_run] at actualSupported
  simpa only [support_pure, Set.mem_singleton_iff] using actualSupported

/-- Outside the selected position, the SAME actual derive result carries known material. -/
theorem evaluated_record_derive_known_outside (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (outside : lineage ≠ direction ∨ index ≠ ordinal)
    (before : State n source P KemSK) (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.derive (lineage, .lineage index)).run before))) :
    ∃ material, result.1.2 = .known material := by
  rw [evaluated_record_derive_lineage_reply crypto world stop direction ordinal lineage index before result supported]
  exact slot_known_outside crypto world direction ordinal lineage index outside

/-- Hidden material in the SAME actual evaluated derive identifies precisely its selected direction and ordinal. -/
theorem evaluated_record_derive_hidden_position (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (before : State n source P KemSK) (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.derive (lineage, .lineage index)).run before)))
    (nonce : CtxNonce) (hidden : result.1.2 = .hidden nonce) :
    lineage = direction ∧ index = ordinal := by
  have reply := evaluated_record_derive_lineage_reply crypto world stop direction ordinal lineage index before result supported
  rw [reply] at hidden
  exact hidden_position crypto world direction ordinal lineage index nonce hidden

/-- Sealing with that SAME actual derived material has selected-query bound zero off-position and at most one on-position. -/
theorem compiled_evaluated_derive_seal_bound (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (before : State n source P KemSK) (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.derive (lineage, .lineage index)).run before)))
    (decode : RawDecoder) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (counter : Nat) :
    ((simulateQ Known.compiler (Material.sealingCall decode result.1.2 context plaintext)).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true)
      (if lineage = direction ∧ index = ordinal then 1 else 0) := by
  by_cases selected : lineage = direction ∧ index = ordinal
  · rw [ite_eq_left selected]
    have capacity : (match result.1.2 with | .hidden _ => 1 | .known _ => 0) ≤ 1 := by
      split <;> omega
    exact (compiled_material_seal_bound decode result.1.2 context plaintext counter).mono capacity
  · have outside : lineage ≠ direction ∨ index ≠ ordinal := by
      by_cases same : lineage = direction
      · exact Or.inr (by intro equal; exact selected ⟨same, equal⟩)
      · exact Or.inl same
    obtain ⟨material, known⟩ :=
      evaluated_record_derive_known_outside crypto world stop direction ordinal lineage index outside before result supported
    rw [ite_eq_right selected, known]
    exact compiled_material_seal_bound decode (.known material) context plaintext counter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_lineage_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_lineage_step_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.slot_known_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.slot_known_outside

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_lineage_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_lineage_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_hidden_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_hidden_position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_evaluated_derive_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_evaluated_derive_seal_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_lineage_step_run includes [simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.slot_known_outside excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_lineage_reply includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_lineage_step_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_lineage_reply, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.slot_known_outside]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_hidden_position includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_lineage_reply, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.hidden_position]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_evaluated_derive_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside]
