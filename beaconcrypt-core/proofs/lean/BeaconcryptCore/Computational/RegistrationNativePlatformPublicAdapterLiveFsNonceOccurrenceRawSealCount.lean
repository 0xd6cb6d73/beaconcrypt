-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceReceiveEntry

/-! The actual context-query arm and fixed-cell evaluator retain the same Known computation. This forward wiring equality supports the selected-query count of the actual raw-seal callback while retaining its full reached state and compiler counter. It supplies no inverse, caller resource certificate or physical cumulative nonce conclusion. -/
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
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)

/-- The actual context-query arm followed by the fixed cell evaluator is the SAME complete Known program. -/
theorem evaluated_ctx_program {A : Type} (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (work : OracleComp Known.Spec A) :
    simulateQ (evaluateCells crypto world stop direction ordinal) (simulateQ ctxQueries work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    change ((do
      let reply ← Known.Spec.query query
      simulateQ (evaluateCells crypto world stop direction ordinal) (simulateQ ctxQueries (rest reply))) :
        OracleComp Known.Spec A) = _
    simp only [ih]

/-- Actual record-world sealing returns its complete original state update after the SAME material call. -/
theorem evaluated_record_seal_world_run {n : Nat}
    (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : RecordState n) :
    simulateQ (evaluateCells crypto world stop direction ordinal)
      ((recordSealWorld decode material context plaintext).run before) = (do
        let reply ← Material.sealingCall decode material context plaintext
        pure (reply, match reply with
          | none => before
          | some record => afterRecordSeal material context record before)) := by
  simp only [recordSealWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluated_ctx_program]
  rfl

/-- The actual full record-world result and compiler counter retain the material's internally derived selected-query cap. -/
theorem compiled_record_seal_world_bound {n : Nat}
    (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : RecordState n) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((recordSealWorld decode material context plaintext).run before))).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) (match material with | .hidden _ => 1 | .known _ => 0) := by
  rw [evaluated_record_seal_world_run]
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map]
  apply (isQueryBoundP_map_iff
    ((simulateQ Known.compiler (Material.sealingCall decode material context plaintext)).run counter) _ _).mpr
  exact compiled_material_seal_bound decode material context plaintext counter

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual raw-seal callback retains its complete reached Native/Word state and compiler counter at the material cap. -/
theorem compiled_raw_seal_word_bound
    (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.rawSealWord decode material context plaintext).run before))).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) (match material with | .hidden _ => 1 | .known _ => 0) := by
  simp only [Component.Records.rawSealWord, recordSealWord, worldWork, nativeWork, StateT.run, simulateQ_map]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP _ _
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_record_seal_world_bound crypto world stop direction ordinal decode material context plaintext
    before.1.1.server.world.world counter

/-- Sealing with the SAME actual evaluated derive material at its reached State is zero off-position and at most one on-position. -/
theorem compiled_derived_raw_seal_word_bound
    (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (before : State n source P KemSK)
    (derived : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) × State n source P KemSK)
    (supported : derived ∈ support (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.derive (lineage, .lineage index)).run before)))
    (decode : RawDecoder) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((Component.Records.rawSealWord decode derived.1.2 context plaintext).run derived.2))).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) (if lineage = direction ∧ index = ordinal then 1 else 0) := by
  by_cases selected : lineage = direction ∧ index = ordinal
  · rw [ite_eq_left selected]
    have capacity : (match derived.1.2 with | .hidden _ => 1 | .known _ => 0) ≤ 1 := by
      split <;> omega
    exact (compiled_raw_seal_word_bound crypto world stop direction ordinal decode derived.1.2 context plaintext
      derived.2 counter).mono capacity
  · have outside : lineage ≠ direction ∨ index ≠ ordinal := by
      by_cases same : lineage = direction
      · exact Or.inr (by intro equal; exact selected ⟨same, equal⟩)
      · exact Or.inl same
    obtain ⟨material, known⟩ :=
      evaluated_record_derive_known_outside crypto world stop direction ordinal lineage index outside before derived supported
    rw [ite_eq_right selected, known]
    exact compiled_raw_seal_word_bound crypto world stop direction ordinal decode (.known material) context plaintext
      derived.2 counter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_seal_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_seal_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_seal_world_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_seal_world_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_raw_seal_word_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_raw_seal_word_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derived_raw_seal_word_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derived_raw_seal_word_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_ctx_program includes [simulateQ_bind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_seal_world_run includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_ctx_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_seal_world_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_seal_world_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_seal_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_raw_seal_word_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_seal_world_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derived_raw_seal_word_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_raw_seal_word_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside]
