-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceReceiveSender

/-! Whole original sealing retains actual capacity reservation, writer coins, reached platform/Word/Frames and refusal charges. Those ordinary draws add zero selected-seal calls; the actual material call supplies the complete hidden-one/known-zero allowance internally. This local allowance is not the final physical/controller certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)

/-- The actual ambient sampler has no selected-seal query, while all original draws remain present. -/
theorem sampling_selected_seal_zero {A : Type} (work : ProbComp A) :
    (Component.Sampling.sample work).IsQueryBoundP (fun query => selectedSealQuery query = true) 0 := by
  induction work using OracleComp.inductionOn with
  | pure value => simp [Component.Sampling.sample]
  | query_bind query rest ih =>
    simp only [Component.Sampling.sample, simulateQ_bind, simulateQ_spec_query,
      Component.Sampling.coin, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp only [selectedSealQuery, Bool.false_eq_true, not_false_eq_true]), fun reply => ?_⟩
    change (Component.Sampling.sample (rest reply)).IsQueryBoundP
      (fun query => selectedSealQuery query = true) 0
    exact ih reply

/-- Compiling complete ordinary probability work retains its full result/counter and adds no selected seal. -/
theorem compiled_coins_selected_seal_zero {A : Type} (work : ProbComp A) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ Known.coin work)).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) 0 := by
  rw [Component.Sampling.compile_program, isQueryBoundP_map_iff]
  exact sampling_selected_seal_zero work

/-- Actual platform work keeps all original probabilistic effects and contributes zero selected seal calls. -/
theorem compiled_platform_selected_seal_zero {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK A : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT P ProbComp A) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((platformWork work).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [platformWork, nativeWork, StateT.run, simulateQ_map, evaluated_ctx_program]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP _ _
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_coins_selected_seal_zero (work.run before.1.1.platform) counter

/-- The actual writer/reservation callback keeps its reached platform and attempted-frame journal with zero selected seals. -/
theorem compiled_writer_selected_seal_zero {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK E : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.writer reserve frame).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [Component.Records.writer, StateT.run, simulateQ_map]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP _ _
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_platform_selected_seal_zero kdf world stop direction ordinal
    (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before counter

/-- The complete original sealing callback inherits exactly hidden-one/known-zero, including every writer and refusal outcome. -/
theorem compiled_sealing_selected_seal_bound {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK E : Type}
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.sealing decode reserve input).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true)
        (match input.material with | .hidden _ => 1 | .known _ => 0) := by
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [Component.Records.sealing, StateT.run, dite_eq_left admitted,
      simulateQ_bind]
    change (((_ >>= _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP _ _
    rw [StateT.run_bind]
    apply isQueryBoundP_bind
      (compiled_raw_seal_word_bound kdf world stop direction ordinal decode input.material
        (Component.Records.rawSealContext input.sequence input.context admitted)
        input.context.plaintext before counter) (m := 0)
    intro head _
    cases answer : head.1.1 with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, isQueryBoundP_pure]
    | some record =>
      simpa only [StateT.run] using compiled_writer_selected_seal_zero kdf world stop direction ordinal reserve
        ⟨input.sequence, input.context.senderId, record.encode⟩ past head.1.2 head.2
  · simp only [Component.Records.sealing, StateT.run, dite_eq_right admitted, simulateQ_pure]
    change (pure _ : OracleComp AdaptiveCtxDynamicKnownKeys.Spec _).IsQueryBoundP _ _
    exact isQueryBoundP_pure _ _ _

/-- The SAME actual derived material and reached State make whole sealing zero off-position and at most one on-position. -/
theorem compiled_derived_sealing_bound {n : Nat} {source : RegistrationNativeMldsa.Source}
    {P KemSK E : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) (lineage : Direction) (index : Nat)
    (before : State n source P KemSK)
    (derived : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) × State n source P KemSK)
    (supported : derived ∈ support (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.derive (lineage, .lineage index)).run before)))
    (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sequence : Std.U64) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.sealing decode reserve ⟨derived.1.2, sequence, context⟩).run past).run derived.2))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (if lineage = direction ∧ index = ordinal then 1 else 0) := by
  by_cases selected : lineage = direction ∧ index = ordinal
  · rw [ite_eq_left selected]
    have capacity : (match derived.1.2 with | .hidden _ => 1 | .known _ => 0) ≤ 1 := by
      split <;> omega
    exact (compiled_sealing_selected_seal_bound decode kdf world stop direction ordinal reserve
      ⟨derived.1.2, sequence, context⟩ past derived.2 counter).mono capacity
  · have outside : lineage ≠ direction ∨ index ≠ ordinal := by
      by_cases same : lineage = direction
      · exact Or.inr (by intro equal; exact selected ⟨same, equal⟩)
      · exact Or.inl same
    obtain ⟨material, known⟩ :=
      evaluated_record_derive_known_outside kdf world stop direction ordinal lineage index outside before derived supported
    rw [ite_eq_right selected, known]
    exact compiled_sealing_selected_seal_bound decode kdf world stop direction ordinal reserve
      ⟨.known material, sequence, context⟩ past derived.2 counter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sampling_selected_seal_zero' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sampling_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_coins_selected_seal_zero' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_coins_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_platform_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_platform_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_writer_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_writer_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_sealing_selected_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_sealing_selected_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derived_sealing_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derived_sealing_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sampling_selected_seal_zero includes [isQueryBoundP_query_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_coins_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Sampling.compile_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sampling_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_platform_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_coins_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_writer_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_platform_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_sealing_selected_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_raw_seal_word_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_writer_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derived_sealing_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_sealing_selected_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside]
