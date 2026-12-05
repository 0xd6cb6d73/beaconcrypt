-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceKernelAllowance

/-! Actual raw/compound receive opening keeps its original shared-hash/cache/open effects and all failure results, while issuing zero selected-seal queries. The complete receive driver will combine this concrete zero with its unchanged derivation callback, without a caller count or frame premise. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal original compound material opening never enters selected sealing, including malformed and known-alias inputs. -/
theorem compiled_material_opening_zero
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (counter : Nat) :
    ((simulateQ Known.compiler (Material.openingCall input)).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) 0 := by
  unfold Material.openingCall
  split
  · simp only [simulateQ_pure, StateT.run_pure, isQueryBoundP_pure]
  · split
    · cases input.material <;>
        simp [Known.compiler, StateT.run, selectedSealQuery]
    · simp only [simulateQ_pure, StateT.run_pure, isQueryBoundP_pure]

/-- Actual opening World keeps its whole changed metadata/reply and the material opening's zero selected-seal count. -/
theorem compiled_opening_world_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : RecordState n) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.openingWorld input).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [Component.Records.openingWorld, StateT.run,
    evaluated_ctx_program, bind_pure_comp, simulateQ_map]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP
    (fun query => selectedSealQuery query = true) 0
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_material_opening_zero input counter

/-- The actual full Word rejoin preserves its complete reached state and adds no selected seal. -/
theorem compiled_opening_word_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.openingWord input).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [Component.Records.openingWord, worldWork, nativeWork, StateT.run, simulateQ_map]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP
    (fun query => selectedSealQuery query = true) 0
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_opening_world_zero kdf world stop direction ordinal input before.1.1.server.world.world counter

/-- The actual frame opening preserves all prior frames and counts zero selected seals. -/
theorem compiled_frame_opening_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.opening input).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  simp only [Component.Records.opening, StateT.run, simulateQ_map]
  change (((_ <$> _) : StateT Nat (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) _).run counter).IsQueryBoundP
    (fun query => selectedSealQuery query = true) 0
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  exact compiled_opening_word_zero kdf world stop direction ordinal input before counter

/-- Actual absent/mistagged getters refuse, while admitted material invokes SAME zero-selected-seal opening and full result map. -/
theorem compiled_receive_open_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (pending : RawCtxInterpretedOpening.Opening ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.receiveOpen pending).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  unfold Component.Records.receiveOpen
  split
  · simp only [StateT.run_pure, simulateQ_pure, isQueryBoundP_pure]
  · simp only [StateT.run_map, simulateQ_map]
    rw [isQueryBoundP_map_iff]
    exact compiled_frame_opening_zero kdf world stop direction ordinal _ past before counter

/-- The complete actual adaptive receive program makes zero selected seals under its original callbacks. -/
theorem compiled_receive_program_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((simulateQ Component.Records.receiveLabels (RawCtxChainReceive.program effect)).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  generalize depth : RawCtxChainReceive.effectRank effect = rank
  induction rank using Nat.strong_induction_on generalizing effect past before counter with
  | h rank ih =>
    cases effect with
    | rejected entry context =>
      simp only [RawCtxChainReceive.program, simulateQ_pure, StateT.run_pure, isQueryBoundP_pure]
    | openRequested pending =>
      simp only [RawCtxChainReceive.program, simulateQ_spec_query,
        Component.Records.receiveLabels, bind_pure_comp, simulateQ_map, StateT.run_map]
      rw [isQueryBoundP_map_iff]
      exact compiled_receive_open_zero kdf world stop direction ordinal pending past before counter
    | kdfRequested pending =>
      simp only [RawCtxChainReceive.program, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, Component.Records.receiveLabels]
      apply isQueryBoundP_bind
        (compiled_frame_derive_selected_seal_zero kdf world stop direction ordinal pending.request
          past before counter) (m := 0)
      intro head _
      exact ih _ (depth ▸ RawCtxChainReceive.normalResume_rank pending head.1.1.1)
        _ head.1.1.2 head.1.2 head.2 rfl

/-- The whole literal Component receive supplies its actual admission internally and counts zero selected seals. -/
theorem compiled_record_receive_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.receive entry sequence context).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_receive_program_zero kdf world stop direction ordinal
    (RawCtxChainReceive.normalBegin entry sequence context) past before counter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_opening_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_opening_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_world_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_world_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_word_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_word_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_opening_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_opening_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_open_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_open_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_program_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_program_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_opening_zero excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_world_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_material_opening_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_word_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_world_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_opening_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_opening_word_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_open_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_opening_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_program_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_frame_derive_selected_seal_zero, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_open_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_program_zero]
