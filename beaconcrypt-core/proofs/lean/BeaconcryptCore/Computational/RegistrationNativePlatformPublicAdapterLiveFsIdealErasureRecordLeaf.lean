-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureServerAccept
/-! Actual record derivation and raw opening retain their original cell step, KDF/hash/opening charges, parser and width branches. A selected raw reply keeps the entire plaintext; known material retains its literal bytes. Every saved snapshot and the full reached local state stay attached to the same computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual directional derive adds one native KDF charge and retains every other stored coordinate. -/
def recordKdfViewedState (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let primitive := before.1.1.1.world.world.primitive
  let after := ((fun key cache =>
    let counts := primitive.1 key cache
    {counts with native := Function.update counts.native RawCtxMixedOwner.CallKind.kdf (counts.native .kdf + 1)}), primitive.2)
  ((replaceViewedPrimitive (source := source) after before.1.1, before.1.2), before.2)

/-- The same original directional step is executed once before its actual native charge is committed. -/
noncomputable def erasedRecordDerive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) := fun before =>
  (fun result => (result, recordKdfViewedState before)) <$> simulateQ cellQueries (step chain)

/-- The complete original derive preserves its reply and entire reached local view without an owner or source-prefix promise. -/
theorem record_derive_view (direction : Direction) (position : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (Records.derive chain).run before =
      (erasedRecordDerive (source := source) chain).run (slotView direction position before) := by
  simp only [Records.derive, erasedRecordDerive, StateT.run, Functor.map_map]
  rfl

/-- The actual derive has only its original directional cell queries. -/
theorem record_derive_queries (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : SlotViewType n source P KemSK) :
    ((erasedRecordDerive (source := source) chain).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simp only [erasedRecordDerive, StateT.run, finish_queries_map_iff]
  exact finish_cell_queries _

/-- Original raw-opening accounting is determined by the actual parser and AD gate, independently of AEAD success. -/
def recordOpeningRecord (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : RecordState n) : RecordState n :=
  match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => before
  | some slices => if admitted : input.context.associatedData.length = 151 then
      Records.afterRawOpening before input slices admitted else before

/-- Commit the exact original hash bill, cache and digest-gated opening charge in the current view only. -/
def recordOpeningViewedState (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  ((replaceViewedPrimitive (source := source)
    (recordOpeningRecord input before.1.1.1.world.world).primitive before.1.1, before.1.2), before.2)

/-- All raw-opening accounting branches preserve the physical owner table internally, so the SAME current classifier is retained. -/
theorem record_opening_commit_view (direction : Direction) (position : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (before : State n source P KemSK) :
    slotView direction position (replaceRecord (recordOpeningRecord input before.1.1.server.world.world) before) =
      recordOpeningViewedState (source := source) input (slotView direction position before) := by
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => simp only [recordOpeningRecord, recordOpeningViewedState, parsed]; rfl
  | some slices =>
    by_cases width : input.context.associatedData.length = 151 <;>
      simp only [recordOpeningRecord, recordOpeningViewedState, parsed, width, _root_.dite_true, _root_.dite_false] <;> rfl

/-- Evaluate only the original outer cell interpretation: the actual raw opening is one literal Material call and its exact reached accounting commit. -/
theorem record_opening_cells_run (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (before : State n source P KemSK) :
    simulateQ (evaluateCells kdf world stop direction position) ((Records.openingWord input).run before) =
      (fun reply => (reply, replaceRecord (recordOpeningRecord input before.1.1.server.world.world) before)) <$>
        Material.openingCall input := by
  rw [Records.openingWord, world_work_run]
  simp only [Records.openingWorld, StateT.run, simulateQ_map, bind_pure_comp, Functor.map_map]
  rw [evaluate_ctx]
  rfl

/-- The selected raw channel keeps the WHOLE plaintext while the known channel remains verbatim; original accounting is committed once. -/
noncomputable def erasedRecordOpening {Kept : Type}
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)) (PayloadReply Kept input.material) := fun before =>
  (fun reply => (reply, recordOpeningViewedState (source := source) input before)) <$> erasedMaterialOpening input

/-- Every raw parser/AD/AEAD branch has the joint whole-reply, full local reached-state and random replay law under Fits alone. -/
theorem record_opening_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map (payloadReplyView keep input.material) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) ((Records.openingWord input).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      ((erasedRecordOpening (source := source) input).run (slotView direction position before))).run
        (next, replay.1, receiveView keep replay.2) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state := StateT.run_map post work state
  have law := material_opening_view keep fits decode crypto input next replay
  have mapped := congrArg (Functor.map (fun result =>
    ((result.1, recordOpeningViewedState (source := source) input (slotView direction position before)), result.2))) law
  rw [record_opening_cells_run]
  simpa only [erasedRecordOpening, StateT.run, simulateQ_map, StateT.run_map, map_apply, Functor.map_map,
    Function.comp_def, Prod.map, Prod.map_apply, record_opening_commit_view] using mapped

/-- The SAME actual raw opening retains the approved class stamp and BOTH original counters jointly with the full reached view. -/
theorem record_opening_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map (payloadReplyView keep input.material) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position) ((Records.openingWord input).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      ((erasedRecordOpening (source := source) input).run (slotView direction position before))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state := StateT.run_map post work state
  have law := material_opening_stamped_view keep fits stamp respects decode crypto input next replay
  have mapped := congrArg (Functor.map (fun result =>
    ((result.1, recordOpeningViewedState (source := source) input (slotView direction position before)), result.2))) law
  rw [record_opening_cells_run]
  simpa only [erasedRecordOpening, StateT.run, simulateQ_map, StateT.run_map, map_apply, Functor.map_map,
    Function.comp_def, Prod.map, Prod.map_apply, record_opening_commit_view] using mapped


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordKdfViewedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordKdfViewedState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordDerive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordDerive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpeningRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpeningRecord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpeningViewedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpeningViewedState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_commit_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_commit_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_cells_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_cells_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordOpening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled_stamped


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_cell_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_commit_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_stamped_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_opening_commit_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
