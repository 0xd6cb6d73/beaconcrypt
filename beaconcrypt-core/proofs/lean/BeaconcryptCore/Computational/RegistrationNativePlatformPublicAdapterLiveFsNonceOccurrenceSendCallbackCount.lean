-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSealCallbackCount

/-! Whole original send accounting retains the same derived material, committed next chain and every reached Frames/Word/counter coordinate. Cell derivation contributes no selected seal; the literal sealing adapter inherits the actual material allowance. Forward support recovery preserves the entire original value and supplies no source inverse or final caller certificate. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Actual Known compilation forward-recovers the ENTIRE original value while dropping only its separate allocation counter. -/
theorem compiled_forward_support {A : Type} (work : OracleComp Known.Spec A) (counter : Nat)
    (result : A × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler work).run counter)) :
    result.1 ∈ support work := by
  apply support_simulateQ_run'_subset Known.compiler work counter
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

/-- The actual directional derive retains its full charge/reply/Word and makes no selected seal. -/
theorem compiled_derive_selected_seal_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : ChainH) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.derive chain).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [Component.Records.derive, StateT.run, simulateQ_map, evaluate_cells]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP (fun query => selectedSealQuery query = true) _
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_coins_selected_seal_zero _ counter

/-- The actual frame lift keeps all reached coordinates and adds no selected seal. -/
theorem compiled_frame_derive_selected_seal_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : ChainH) (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.frameDerive chain).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [Component.Records.frameDerive, StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map]
  rw [isQueryBoundP_map_iff]
  exact compiled_derive_selected_seal_zero kdf world stop direction ordinal chain before counter

/-- The literal send adapter maps only ciphertext and retains the complete whole-sealing allowance. -/
theorem compiled_send_seal_bound
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.sendSeal decode reserve pending).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true)
        (match pending.material with | .hidden _ => 1 | .known _ => 0) := by
  simp only [Component.Records.sendSeal, StateT.run_map, simulateQ_map]
  rw [isQueryBoundP_map_iff]
  exact compiled_sealing_selected_seal_bound decode kdf world stop direction ordinal reserve
    ⟨pending.material, pending.sequence, pending.context⟩ past before counter

/-- The SAME actual compiled frame-derive reply recovers its full evaluated derive result and original frames. -/
theorem compiled_frame_derive_origin
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : ChainH) (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((ChainH × Slot) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.frameDerive chain).run past).run before))).run counter)) :
    (result.1.1.1, result.1.2) ∈ support (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.derive chain).run before)) ∧ result.1.1.2 = past := by
  have actual := compiled_forward_support _ counter result supported
  simp only [Component.Records.frameDerive, StateT.run_lift, bind_pure_comp,
    StateT.run_map, simulateQ_map, support_map] at actual
  obtain ⟨derived, reached, equal⟩ := actual
  rcases result with ⟨result, next⟩
  dsimp only at equal ⊢
  subst result
  exact ⟨reached, rfl⟩

private theorem send_interpreted_support {ι κ A : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (implementation : QueryImpl spec (OracleComp target)) (work : OracleComp spec A) (result : A)
    (supported : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn generalizing result with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, supported⟩ := supported
    exact (mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query _ _, ih reply _ supported⟩

/-- The actual derived reply internally supplies the exact pending selected-coordinate allowance for send sealing. -/
theorem compiled_ready_send_seal_bound
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (head : (((ChainH × Slot) × Frames) × State n source P KemSK) × Nat)
    (supported : head ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.frameDerive pending.request).run past).run before))).run counter)) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.sendSeal decode reserve (RawCtxChainSend.ready pending head.1.1.1)).run
        head.1.1.2).run head.1.2))).run head.2).IsQueryBoundP
          (fun query => selectedSealQuery query = true) (sendCharge direction ordinal (.requested pending)) := by
  have actual := compiled_frame_derive_origin kdf world stop direction ordinal pending.request
    past before counter head supported
  have base := compiled_send_seal_bound decode kdf world stop direction ordinal reserve
    (RawCtxChainSend.ready pending head.1.1.1) head.1.1.2 head.1.2 head.2
  cases requested : pending.request with
  | mk lineage handle =>
    cases handle with
    | known chain =>
      have original := send_interpreted_support (evaluateCells kdf world stop direction ordinal)
        ((Component.Records.derive pending.request).run before) _ actual.1
      rw [requested] at original
      obtain ⟨next, material, equal⟩ := record_derive_known_next lineage chain before
        (head.1.1.1, head.1.2) original
      have known : head.1.1.1.2 = .known material := congrArg Prod.snd equal
      simpa only [sendCharge, requested, RawCtxChainSend.ready, known] using base
    | lineage index =>
      by_cases selected : lineage = direction ∧ index = ordinal
      · have cap : (match (RawCtxChainSend.ready pending head.1.1.1).material with
            | .hidden _ => 1 | .known _ => 0) ≤ 1 := by split <;> omega
        simpa only [sendCharge, requested, ite_eq_left selected] using base.mono cap
      · have outside : lineage ≠ direction ∨ index ≠ ordinal := by
          by_cases same : lineage = direction
          · exact Or.inr (by intro equal; exact selected ⟨same, equal⟩)
          · exact Or.inl same
        have reached : (head.1.1.1, head.1.2) ∈ support
            (simulateQ (evaluateCells kdf world stop direction ordinal)
              ((Component.Records.derive (lineage, .lineage index)).run before)) := by
          simpa only [requested] using actual.1
        obtain ⟨material, known⟩ := evaluated_record_derive_known_outside kdf world stop direction ordinal
          lineage index outside before (head.1.1.1, head.1.2) reached
        change head.1.1.1.2 = .known material at known
        simpa only [sendCharge, requested, ite_eq_right selected, RawCtxChainSend.ready, known] using base

/-- The actual complete send program internally pays exactly its entered selected-coordinate allowance. -/
theorem compiled_send_program_bound
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (start : RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((simulateQ (Component.Records.sendLabels decode reserve)
        (RawCtxChainSend.program start)).run past).run before))).run counter).IsQueryBoundP
          (fun query => selectedSealQuery query = true) (sendCharge direction ordinal start) := by
  cases start with
  | exhausted entry context =>
    simp only [RawCtxChainSend.program, simulateQ_pure, StateT.run_pure, sendCharge, isQueryBoundP_pure]
  | requested pending =>
    simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, Component.Records.sendLabels, bind_pure_comp, simulateQ_map, StateT.run_map]
    rw [← Nat.zero_add (sendCharge direction ordinal (.requested pending))]
    apply isQueryBoundP_bind
      (compiled_frame_derive_selected_seal_zero kdf world stop direction ordinal pending.request
        past before counter) (m := sendCharge direction ordinal (.requested pending))
    intro head supported
    rw [isQueryBoundP_map_iff]
    exact compiled_ready_send_seal_bound decode kdf world stop direction ordinal reserve
      pending past before counter head supported

/-- The whole literal Component send supplies its actual normal-begin branch internally and retains every reached state. -/
theorem compiled_record_send_bound
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.send decode reserve entry context).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true)
        (sendCharge direction ordinal (RawCtxChainSend.normalBegin entry context)) :=
  compiled_send_program_bound decode kdf world stop direction ordinal reserve
    (RawCtxChainSend.normalBegin entry context) past before counter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derive_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derive_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_selected_seal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_ready_send_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_ready_send_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support includes [support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derive_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_coins_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_derive_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_sealing_selected_seal_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_origin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_ready_send_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_record_derive_known_outside]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_program_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_ready_send_seal_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_selected_seal_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_program_bound]
