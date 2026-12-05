-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSeal
/-! The actual record writer runs the original platform computation and retains its same returned bytes and reached P. Every attempted frame and the original native writer charge remain attached to that same result, including reservation or serialization failure. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The literal original native charge keeps every other bill and complete stored coordinate. -/
def recordNativeViewedCharge (kind : RawCtxMixedOwner.CallKind) (before : SlotViewType n source P KemSK) :
    SlotViewType n source P KemSK :=
  let primitive := before.1.1.1.world.world.primitive
  let after := ((fun key cache =>
    let counts := primitive.1 key cache
    {counts with native := Function.update counts.native kind (counts.native kind + 1)}), primitive.2)
  ((replaceViewedPrimitive (source := source) after before.1.1, before.1.2), before.2)

/-- The SAME actual native charge preserves the complete local state view for every original call kind. -/
theorem record_native_charge_view (direction : Direction) (position : Nat)
    (kind : RawCtxMixedOwner.CallKind) (before : State n source P KemSK) :
    slotView direction position (Records.chargeNative kind before) =
      recordNativeViewedCharge (source := source) kind (slotView direction position before) := by
  rfl

/-- The original platform writer result, attempted frame and native writer charge remain one reached execution. -/
noncomputable def erasedRecordWriter (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (Option Pqxdh.Bytes) := fun past before =>
  (fun result => ((result.1, past ++ [frame]), recordNativeViewedCharge (source := source) .writer result.2)) <$>
    ((erasedPlatformWork (source := source) (RegistrationNativePlatformOrdinaryWriter.write reserve frame)).run before)

/-- The actual writer retains its original optional bytes, ALL attempted frames and SAME reached full Word/P state jointly. -/
theorem record_writer_view (direction : Direction) (position : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (((Records.writer reserve frame).run past).run before) =
      (((erasedRecordWriter (source := source) reserve frame).run past).run (slotView direction position before)) := by
  have law := platform_work_view direction position (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before
  have mapped := congrArg (Functor.map (fun result =>
    ((result.1, past ++ [frame]), recordNativeViewedCharge (source := source) .writer result.2))) law
  simpa only [Records.writer, erasedRecordWriter, StateT.run, Functor.map_map,
    Function.comp_def, Prod.map, Prod.map_apply, id_eq, ← record_native_charge_view] using mapped

/-- The SAME actual platform writer and charge have only their original retained coin queries. -/
theorem erased_record_writer_queries
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (((erasedRecordWriter (source := source) reserve frame).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  simp only [erasedRecordWriter, StateT.run]
  apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
  exact bundle_platform_queries (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before

/-- The original SAME actual writer supplies its retained-query condition internally on its full reached state. -/
theorem record_writer_queries (direction : Direction) (position : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Records.writer reserve frame).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [record_writer_view]
  exact erased_record_writer_queries reserve frame past (slotView direction position before)

/-- The actual writer preserves SAME optional bytes/ALL attempted frames/full reached Word/P and original replay/counters under Fits alone. -/
theorem record_writer_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.writer reserve frame).run past).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordWriter (source := source) reserve frame).run past).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop (Prod.map id (slotView direction position))
    _ _ (record_writer_view direction position reserve frame past before)
    (record_writer_queries direction position reserve frame past before) (next, replay)

/-- The SAME actual writer preserves the approved stamp, BOTH counters and actual failed/successful platform result jointly. -/
theorem record_writer_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.writer reserve frame).run past).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordWriter (source := source) reserve frame).run past).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop
    (Prod.map id (slotView direction position)) _ _ (record_writer_view direction position reserve frame past before)
    (record_writer_queries direction position reserve frame past before) (next, replay)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordNativeViewedCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordNativeViewedCharge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordWriter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_writer_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_writer_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.platform_work_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_writer_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.bundle_platform_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
