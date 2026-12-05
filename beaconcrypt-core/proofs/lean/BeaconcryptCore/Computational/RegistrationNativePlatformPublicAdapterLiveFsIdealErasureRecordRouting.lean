-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordNativeMask
/-! Public Records keeps its original initial Native mask and actual reached final mask. Original guarded physical work, optional owner routing, full charged state, replay and EACH OWN saved read remain actual. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

/-- Actual guarded work is followed by the original reached-state mask in the ideal view. -/
noncomputable def erasedRecordFinished {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordWorldReplyAt Kept (recordWorldArguments (source := source) kdf world direction position route frameDecode query before)
        query × SlotViewType n source P KemSK) :=
  (fun result => (result.1, maskViewedSlot (source := source) result.2)) <$>
    erasedRecordGuarded (source := source) keep kdf world stop direction position reserve route frameDecode query before

/-- The original public finishNative wrapper masks the ACTUAL reached guarded state through the ordinary compiler, with no supplied mask law. -/
theorem record_finished_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Component.finishNative (Records.guardedRecordWord reserve route frameDecode query)).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only
  rw [record_finish_native_step]
  simp only [erasedRecordFinished, simulateQ_map, StateT.run_map, Functor.map_map]
  have joined := congrArg (fun work =>
    (fun result => ((result.1.1, maskViewedSlot (source := source) result.1.2), result.2)) <$> work)
    (record_guarded_compiled keep direction position fits decode crypto kdf world stop reserve route frameDecode query before next replay)
  simp only [Functor.map_map] at joined
  refine Eq.trans ?_ joined
  apply record_map_congr_at_support
  intro actual _
  exact congrArg (fun viewed =>
    ((recordWorldReplyViewAt keep (recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)) query actual.1.1, viewed), (Prod.map id (Prod.map id (receiveView keep))) actual.2))
    (record_slot_view_mask_native direction position actual.1.2)

/-- The original public finishNative wrapper masks the ACTUAL reached guarded state through the stamped compiler, with no supplied mask law. -/
theorem record_finished_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Component.finishNative (Records.guardedRecordWord reserve route frameDecode query)).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only
  rw [record_finish_native_step]
  simp only [erasedRecordFinished, simulateQ_map, StateT.run_map, Functor.map_map]
  have joined := congrArg (fun work =>
    (fun result => ((result.1.1, maskViewedSlot (source := source) result.1.2), result.2)) <$> work)
    (record_guarded_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve route frameDecode query before next replay)
  simp only [Functor.map_map] at joined
  refine Eq.trans ?_ joined
  apply record_map_congr_at_support
  intro actual _
  exact congrArg (fun viewed =>
    ((recordWorldReplyViewAt keep (recordWorldArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)) query actual.1.1, viewed), (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) actual.2))
    (record_slot_view_mask_native direction position actual.1.2)

/-- Exact original public dispatch: Beacon lookup follows the installed Native mask; missing owners retain that masked state, and present owners use their actual worldOwner. -/
theorem record_public_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    (Records.recordQueries reserve route frameDecode query).run before =
      (match query with
      | .inl serverQuery =>
        (Component.finishNative (Records.guardedRecordWord reserve route frameDecode (.inl serverQuery))).run before
      | .inr (publicOwner, .inl plaintext) =>
        match before.1.1.beacons[publicOwner]? with
        | none => pure (none, recordMaskedNativeState before)
        | some selected =>
          (Component.finishNative (Records.guardedRecordWord reserve route frameDecode
            (.inr (selected.worldOwner, .inl plaintext)))).run (recordMaskedNativeState before)
      | .inr (publicOwner, .inr raw) =>
        match before.1.1.beacons[publicOwner]? with
        | none => pure (core.option.Option.None, recordMaskedNativeState before)
        | some selected =>
          (Component.finishNative (Records.guardedRecordWord reserve route frameDecode
            (.inr (selected.worldOwner, .inr raw)))).run (recordMaskedNativeState before)) := by
  cases query with
  | inl serverQuery => rfl
  | inr ownerQuery =>
    rcases ownerQuery with ⟨publicOwner, ownerQuery⟩
    cases ownerQuery <;>
      simp only [Records.recordQueries, StateT.run_bind, record_get_native_step, pure_bind, maskNative] <;>
      cases before.1.1.beacons[publicOwner]? <;> rfl

/-- Local arguments at an explicit optional route; the complete public endpoint supplies its actual route internally. -/
noncomputable def recordPublicArgumentsAt
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : SlotViewType n source P KemSK) (chosen : Option Nat) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match query with
  | .inl serverQuery => recordWorldArguments (source := source) kdf world direction position route frameDecode (.inl serverQuery) before
  | .inr (_, ownerQuery) =>
    match chosen with
    | none => none
    | some worldOwner => recordWorldArguments (source := source) kdf world direction position route frameDecode
        (.inr (worldOwner, ownerQuery)) (maskViewedSlot (source := source) before)

/-- Actual public reply arguments use the selected physical route AFTER the original initial Native mask. -/
noncomputable def recordPublicArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : SlotViewType n source P KemSK) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  recordPublicArgumentsAt (source := source) kdf world direction position route frameDecode query before
    (match query with | .inl _ => none | .inr (publicOwner, _) => recordViewedFrontendRoute (source := source) before publicOwner)

/-- Local work at an explicit optional route, retaining the actual initial and reached masks. -/
noncomputable def erasedRecordPublicAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : SlotViewType n source P KemSK) (chosen : Option Nat) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordWorldReplyAt Kept (recordPublicArgumentsAt (source := source) kdf world direction position route frameDecode query before chosen)
        query × SlotViewType n source P KemSK) := by
  cases query with
  | inl serverQuery =>
    exact erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode (.inl serverQuery) before
  | inr ownerQuery =>
    rcases ownerQuery with ⟨publicOwner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      cases chosen with
      | none => exact pure (none, maskViewedSlot (source := source) before)
      | some worldOwner =>
        exact erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode
          (.inr (worldOwner, .inl plaintext)) (maskViewedSlot (source := source) before)
    | inr raw =>
      cases chosen with
      | none => exact pure (none, maskViewedSlot (source := source) before)
      | some worldOwner =>
        exact erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode
          (.inr (worldOwner, .inr raw)) (maskViewedSlot (source := source) before)

/-- Original public routing supplies its actual optional route internally, with no caller selection certificate. -/
noncomputable def erasedRecordPublic {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec Kept)
      (RecordWorldReplyAt Kept (recordPublicArguments (source := source) kdf world direction position route frameDecode query before)
        query × SlotViewType n source P KemSK) :=
  erasedRecordPublicAt (source := source) keep kdf world stop direction position reserve route frameDecode query before
    (match query with | .inl _ => none | .inr (publicOwner, _) => recordViewedFrontendRoute (source := source) before publicOwner)

/-- The complete ORIGINAL public Records ordinary compiler handles actual masks, lookup, route, guard and reached publication internally. -/
theorem record_public_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    let arguments := recordPublicArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.recordQueries reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (erasedRecordPublic (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, receiveView keep replay.2) := by
  dsimp only
  rw [record_public_step]
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      exact record_finished_compiled keep direction position fits decode crypto kdf world stop reserve route frameDecode (.inl (.inl input)) before next replay
    | inr raw =>
      exact record_finished_compiled keep direction position fits decode crypto kdf world stop reserve route frameDecode (.inl (.inr raw)) before next replay
  | inr ownerQuery =>
    rcases ownerQuery with ⟨publicOwner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      dsimp only [recordPublicArguments, erasedRecordPublic]
      cases selected : before.1.1.beacons[publicOwner]? with
      | none =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = none := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt, simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure', Prod.map, id_eq,
          recordWorldReplyViewAt, recordOwnerReplyViewAt, record_slot_view_mask_native]
      | some owner =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = some owner.worldOwner := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt]
        have joined := record_finished_compiled keep direction position fits decode crypto kdf world stop reserve route frameDecode
          (.inr (owner.worldOwner, .inl plaintext)) (recordMaskedNativeState before) next replay
        dsimp only at joined
        rw [record_slot_view_mask_native] at joined
        exact joined
    | inr raw =>
      dsimp only [recordPublicArguments, erasedRecordPublic]
      cases selected : before.1.1.beacons[publicOwner]? with
      | none =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = none := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt, simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure', Prod.map, id_eq,
          recordWorldReplyViewAt, recordOwnerReplyViewAt, recordOpenReplyViewAt, record_slot_view_mask_native]
      | some owner =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = some owner.worldOwner := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt]
        have joined := record_finished_compiled keep direction position fits decode crypto kdf world stop reserve route frameDecode
          (.inr (owner.worldOwner, .inr raw)) (recordMaskedNativeState before) next replay
        dsimp only at joined
        rw [record_slot_view_mask_native] at joined
        exact joined

/-- The complete ORIGINAL public Records stamped compiler handles actual masks, lookup, route, guard and reached publication internally. -/
theorem record_public_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    let arguments := recordPublicArguments (source := source) kdf world direction position route frameDecode query
      (slotView direction position before)
    Prod.map
      (Prod.map (recordWorldReplyViewAt keep arguments query) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((Records.recordQueries reserve route frameDecode query).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (erasedRecordPublic (source := source) keep kdf world stop direction position reserve route frameDecode query
        (slotView direction position before))).run (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  dsimp only
  rw [record_public_step]
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      exact record_finished_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve route frameDecode (.inl (.inl input)) before next replay
    | inr raw =>
      exact record_finished_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve route frameDecode (.inl (.inr raw)) before next replay
  | inr ownerQuery =>
    rcases ownerQuery with ⟨publicOwner, ownerQuery⟩
    cases ownerQuery with
    | inl plaintext =>
      dsimp only [recordPublicArguments, erasedRecordPublic]
      cases selected : before.1.1.beacons[publicOwner]? with
      | none =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = none := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt, simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure', Prod.map, id_eq,
          recordWorldReplyViewAt, recordOwnerReplyViewAt, record_slot_view_mask_native]
      | some owner =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = some owner.worldOwner := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt]
        have joined := record_finished_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve route frameDecode
          (.inr (owner.worldOwner, .inl plaintext)) (recordMaskedNativeState before) next replay
        dsimp only at joined
        rw [record_slot_view_mask_native] at joined
        exact joined
    | inr raw =>
      dsimp only [recordPublicArguments, erasedRecordPublic]
      cases selected : before.1.1.beacons[publicOwner]? with
      | none =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = none := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt, simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure', Prod.map, id_eq,
          recordWorldReplyViewAt, recordOwnerReplyViewAt, recordOpenReplyViewAt, record_slot_view_mask_native]
      | some owner =>
        have actualRoute : recordViewedFrontendRoute (source := source) (slotView direction position before) publicOwner = some owner.worldOwner := by
          rw [record_frontend_route_slot_view, selected]
          rfl
        rw [actualRoute]
        simp only [recordPublicArgumentsAt, erasedRecordPublicAt]
        have joined := record_finished_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop reserve route frameDecode
          (.inr (owner.worldOwner, .inr raw)) (recordMaskedNativeState before) next replay
        dsimp only at joined
        rw [record_slot_view_mask_native] at joined
        exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordFinished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordFinished
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArgumentsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArgumentsAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublicAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublicAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublic
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordFinished includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordGuarded,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.maskViewedSlot]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_native_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finish_native_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_map_congr_at_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArgumentsAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedFrontendRoute]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublic includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordPublicAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedFrontendRoute]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frontend_route_slot_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frontend_route_slot_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_slot_view_mask_native]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
