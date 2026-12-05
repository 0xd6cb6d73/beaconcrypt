-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureInitialSuffix

/-! The actual cellOpening internally resolves its original root lookup and first-cell step, then executes the same erased suffix once. Missing-chain refusal and both compiled random/class-stamped full-result laws retain every reached local and Word coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhJointKdfGame
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The canonical actual cell opening uses its entering projected root table and the exact deterministic first step; it adds no query or sample. -/
noncomputable def erasedInitialCellOpening {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : List (OwnerViewType n source P)) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (((RustM (core.result.Result (pqxdh.BeaconEstablished × session.SessionBinding × Kernel × (Slice U8 ⊕ Nat))
        pqxdh.BeaconAborted) × List (OwnerViewType n source P)) × Env) ×
          (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × SlotViewType n source P KemSK)) :=
  match RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
      (before.2.1.1.2.2.2.1 ready.reference) with
  | none => pure (((.div, owners), environment), before)
  | some (first, second) =>
    let derived := actualCellStep kdf world direction position first
    erasedInitialSuffix (source := source) keep direction position ready first second derived.1 derived.2 context owners environment before

/-- The complete actual cellOpening internally supplies its lookup and selected-site facts, retaining every failure and the same full compiled random-replay result. -/
theorem initial_cell_compiled_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (projectInitialLocals direction position) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.cellOpening kdf ready context).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedInitialCellOpening (source := source) keep kdf world direction position ready context
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2))).run (next, (replay.1, receiveView keep replay.2)) := by
  have roots : (slotView direction position before.2).1.1.2.2.2.1 ready.reference =
      before.2.1.1.roots ready.reference := rfl
  rw [initial_cell_opening_evaluated]
  simp only [erasedInitialCellOpening, roots]
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
      (before.2.1.1.roots ready.reference) with
  | none =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | some pair =>
    rcases pair with ⟨first, second⟩
    exact initial_suffix_compiled_view keep decode crypto kdf world stop direction position fits
      (before.2.1.1.roots ready.reference) first second found ready context owners environment before next replay

/-- The same entire actual cellOpening preserves the approved dynamic class stamp and BOTH counters without a caller lookup/site/lineage certificate. -/
theorem initial_cell_compiled_stamped_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (projectInitialLocals direction position) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.cellOpening kdf ready context).run owners).run environment).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedInitialCellOpening (source := source) keep kdf world direction position ready context
        (projectedOwners direction position before.2.1.1 owners) environment
        (before.1, slotView direction position before.2))).run
          (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have roots : (slotView direction position before.2).1.1.2.2.2.1 ready.reference =
      before.2.1.1.roots ready.reference := rfl
  rw [initial_cell_opening_evaluated]
  simp only [erasedInitialCellOpening, roots]
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
      (before.2.1.1.roots ready.reference) with
  | none =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | some pair =>
    rcases pair with ⟨first, second⟩
    exact initial_suffix_compiled_stamped_view keep stamp respects decode crypto kdf world stop direction position fits
      (before.2.1.1.roots ready.reference) first second found ready context owners environment before next replay

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialCellOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedInitialCellOpening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_stamped_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_opening_evaluated,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_compiled_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_opening_evaluated,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_suffix_compiled_stamped_view]
