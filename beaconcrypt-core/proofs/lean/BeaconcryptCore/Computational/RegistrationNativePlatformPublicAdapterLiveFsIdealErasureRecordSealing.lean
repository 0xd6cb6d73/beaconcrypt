-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordWriter
/-! The actual outer record sealing callback checks its original AD width internally. It retains the charged refusal, failed raw seal, or same reached writer continuation with all attempted frames and complete local state. No admission, successful seal, reservation or cost promise is supplied by the caller. -/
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
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The literal original AD guard retains its refusal charge and SAME raw-seal or writer result/state. -/
noncomputable def erasedRecordSealing (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)) (Option Pqxdh.Bytes) := fun past before =>
  if admitted : input.context.associatedData.length = 151 then do
    let head ← (erasedRecordRawSeal (source := source) decode input.material
      (Records.rawSealContext input.sequence input.context admitted) input.context.plaintext).run before
    match head.1 with
    | none => pure ((none, past), head.2)
    | some record => ((erasedRecordWriter (source := source) reserve
        ⟨input.sequence, input.context.senderId, record.encode⟩).run past).run head.2
  else pure ((none, past), recordNativeViewedCharge (source := source) .sealing before)

/-- The complete actual outer seal jointly preserves its original optional bytes/ALL Frames/full reached Word/P through AD refusal and seal/writer failure or success. -/
theorem record_sealing_view (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (((Records.sealing decode reserve input).run past).run before) =
      (((erasedRecordSealing (source := source) decode reserve input).run past).run (slotView direction position before)) := by
  unfold Records.sealing erasedRecordSealing
  simp only [StateT.run]
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [dite_eq_left admitted]
    rw [map_bind]
    let follow : (Option CtxRomRecord × SlotViewType n source P KemSK) →
        OracleComp ServiceSpec ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
          SlotViewType n source P KemSK) := fun head =>
      match head.1 with
      | none => pure ((none, past), head.2)
      | some record => ((erasedRecordWriter (source := source) reserve
          ⟨input.sequence, input.context.senderId, record.encode⟩).run past).run head.2
    calc
      _ = ((Prod.map id (slotView direction position) <$>
        (Records.rawSealWord decode input.material
          (Records.rawSealContext input.sequence input.context admitted) input.context.plaintext).run before) >>= follow) := by
        rw [bind_map_left]
        congr 1
        funext head
        rcases head with ⟨reply, state⟩
        cases reply with
        | none => simp only [Prod.map, id_eq, map_pure]
        | some record =>
          simpa only [follow, StateT.run, Prod.map, id_eq] using record_writer_view direction position reserve
            ⟨input.sequence, input.context.senderId, record.encode⟩ past state
      _ = _ := by
        rw [record_raw_seal_view]
        rfl
  · simp only [dite_eq_right admitted, map_pure, Prod.map, id_eq, record_native_charge_view]

/-- The complete actual sealing guard supplies only original retained raw-seal and writer queries, including refusal/failure. -/
theorem erased_record_sealing_queries (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (((erasedRecordSealing (source := source) decode reserve input).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  unfold erasedRecordSealing
  simp only [StateT.run]
  split_ifs with admitted
  · apply allQueriesSatisfy_bind
    · exact erased_record_raw_seal_queries decode input.material
        (Records.rawSealContext input.sequence input.context admitted) input.context.plaintext before
    · rintro ⟨reply, state⟩
      cases reply with
      | none => exact allQueriesSatisfy_pure _ _
      | some record =>
        exact erased_record_writer_queries reserve
          ⟨input.sequence, input.context.senderId, record.encode⟩ past state
  · exact allQueriesSatisfy_pure _ _

/-- The SAME actual original outer seal supplies its retained-query condition internally on the full reached state. -/
theorem record_sealing_queries (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Records.sealing decode reserve input).run past).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [record_sealing_view]
  exact erased_record_sealing_queries decode reserve input past (slotView direction position before)

/-- The complete actual outer seal jointly preserves its original optional bytes/ALL Frames/full reached Word/P and replay/counters under Fits alone. -/
theorem record_sealing_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.sealing decode reserve input).run past).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordSealing (source := source) decode reserve input).run past).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop (Prod.map id (slotView direction position))
    _ _ (record_sealing_view direction position decode reserve input past before)
    (record_sealing_queries direction position decode reserve input past before) (next, replay)

/-- The SAME outer AD guard/seal/writer continuation preserves the approved stamp, BOTH counters and actual refused/failed/successful result jointly. -/
theorem record_sealing_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.sealing decode reserve input).run past).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordSealing (source := source) decode reserve input).run past).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop
    (Prod.map id (slotView direction position)) _ _ (record_sealing_view direction position decode reserve input past before)
    (record_sealing_queries direction position decode reserve input past before) (next, replay)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSealing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_sealing_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_raw_seal_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_writer_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_native_charge_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_sealing_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_raw_seal_queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_writer_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_sealing_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
