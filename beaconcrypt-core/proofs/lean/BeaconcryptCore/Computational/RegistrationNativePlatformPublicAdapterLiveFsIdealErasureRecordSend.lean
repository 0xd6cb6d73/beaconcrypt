-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordSendCallback
/-! The complete original send program retains its exhausted result or actual KDF reply followed by the same sealing/publication result. Its returned advanced kernel, optional ciphertext, attempted frames and full charged local state come from that one execution, including seal or writer failure. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The literal original send labels keep the actual frame KDF and same metadata-wrapped sealing callbacks. -/
noncomputable def erasedRecordSendLabels (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl (Records.SendLabelSpec Slot)
      (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)))
  | .inl chain => StateT.lift (erasedRecordDerive (source := source) chain)
  | .inr pending => erasedRecordSendSeal decode reserve pending

/-- The complete kept send runs the original finite execute AST with those SAME actual callbacks. -/
noncomputable def erasedRecordSend (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec))
      (Kernel × Option RawCtxSourceSend.Encrypted) :=
  simulateQ (erasedRecordSendLabels decode reserve) (RawCtxChainSend.execute entry context)

/-- The original exhausted/requested send program preserves its SAME advanced kernel/reply/Frames/full charged state without a caller success or execution certificate. -/
theorem record_send_program_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (start : RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (((simulateQ (Records.sendLabels decode reserve) (RawCtxChainSend.program start)).run past).run before) =
      (((simulateQ (erasedRecordSendLabels (source := source) decode reserve)
        (RawCtxChainSend.program start)).run past).run (slotView direction position before)) := by
  cases start with
  | exhausted entry context =>
    simp only [RawCtxChainSend.program, simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
  | requested pending =>
    simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map,
      Records.sendLabels, erasedRecordSendLabels, StateT.run_bind, StateT.run_map, bind_pure_comp]
    rw [map_bind]
    let follow : (((ChainH × Slot) × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
        SlotViewType n source P KemSK) →
        OracleComp ServiceSpec (((Kernel × Option RawCtxSourceSend.Encrypted) ×
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
      fun head => (fun sealed => ((((RawCtxChainSend.ready pending head.1.1).advanced, sealed.1.1), sealed.1.2), sealed.2)) <$>
        (((erasedRecordSendSeal (source := source) decode reserve (RawCtxChainSend.ready pending head.1.1)).run head.1.2).run head.2)
    calc
      _ = ((Prod.map id (slotView direction position) <$>
        ((Records.frameDerive pending.request).run past).run before) >>= follow) := by
        rw [bind_map_left]
        congr 1
        funext head
        rcases head with ⟨⟨reply, reachedFrames⟩, reached⟩
        have law := record_send_seal_view direction position decode reserve (RawCtxChainSend.ready pending reply) reachedFrames reached
        have mapped := congrArg (Functor.map (fun sealed =>
          ((((RawCtxChainSend.ready pending reply).advanced, sealed.1.1), sealed.1.2), sealed.2))) law
        simp only [StateT.run, Functor.map_map, Prod.map, id_eq] at mapped ⊢
        convert mapped using 1; rfl
      _ = _ := by
        rw [record_frame_derive_view]
        rfl

/-- The complete actual send retains the SAME returned kernel/optional ciphertext/ALL Frames/full reached Word/P jointly, including exhaustion and failure. -/
theorem record_send_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (((Records.send decode reserve entry context).run past).run before) =
      (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before)) := by
  unfold Records.send erasedRecordSend RawCtxChainSend.execute
  exact record_send_program_view direction position decode reserve (RawCtxChainSend.normalBegin entry context) past before

/-- The kept original send program supplies its retained-query restriction internally, on the same KDF reply and reached Frames/state. -/
theorem erased_record_send_program_queries (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (start : RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (((simulateQ (erasedRecordSendLabels decode reserve) (RawCtxChainSend.program start)).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  cases start with
  | exhausted entry context =>
    simp only [RawCtxChainSend.program, simulateQ_pure, StateT.run_pure]
    exact OracleComp.allQueriesSatisfy_pure _ _
  | requested pending =>
    simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map,
      erasedRecordSendLabels, StateT.run_bind, StateT.run_map, bind_pure_comp]
    apply OracleComp.allQueriesSatisfy_bind
    · exact erased_record_frame_derive_queries pending.request past before
    · intro head
      apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
      exact erased_record_send_seal_queries decode reserve (RawCtxChainSend.ready pending head.1.1) head.1.2 head.2

/-- The complete kept actual send supplies the original retained-query restriction without a caller query certificate. -/
theorem erased_record_send_queries (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (((erasedRecordSend decode reserve entry context).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  unfold erasedRecordSend RawCtxChainSend.execute
  exact erased_record_send_program_queries decode reserve (RawCtxChainSend.normalBegin entry context) past before

/-- The complete original send's retained-query fact follows from that SAME joint full-state view. -/
theorem record_send_queries (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Records.send decode reserve entry context).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [record_send_view]
  exact erased_record_send_queries decode reserve entry context past (slotView direction position before)

/-- The complete original actual send jointly preserves its returned kernel/optional ciphertext/ALL Frames/full reached Word/P and replay/counters under Fits alone. -/
theorem record_send_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.send decode reserve entry context).run past).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop (Prod.map id (slotView direction position))
    _ _ (record_send_view direction position decode reserve entry context past before)
    (record_send_queries direction position decode reserve entry context past before) (next, replay)

/-- The SAME complete original send preserves the approved stamp, BOTH counters and actual exhausted/failed/successful result jointly. -/
theorem record_send_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.send decode reserve entry context).run past).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop
    (Prod.map id (slotView direction position)) _ _ (record_send_view direction position decode reserve entry context past before)
    (record_send_queries direction position decode reserve entry context past before) (next, replay)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendLabels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_program_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_program_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_frame_derive_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_seal_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_program_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_frame_derive_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_seal_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
