-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordPending
/-! The complete original finite receive path first prepares either its rejected entry or actual pending opening using only its original KDF callbacks. The same opening and kernel publication then follow on that same reached state. This local operational split adds no admission, frame, source, cost or successful-execution promise. -/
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
open RawCtxInterpretedOpening RawCtxMaterialInterpretation RawCtxChainInterpretation
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The original finite KDF prefix returns its actual rejected kernel or actual pending opening, without reading any plaintext. -/
noncomputable def recordReceivePrepare {Send Receive Material Context : Type}
    (effect : RawCtxChainReceive.Effect Send Receive Material Context) :
    OracleComp (Receive →ₒ (Receive × Material))
      (RefinedRatchet Send Receive Material ⊕ Opening Send Receive Material Context) :=
  match effect with
  | .rejected entry _ => pure (.inl entry)
  | .openRequested pending => pure (.inr pending)
  | .kdfRequested pending => do
    let reply ← (Receive →ₒ (Receive × Material)).query pending.request
    recordReceivePrepare (RawCtxChainReceive.normalResume pending reply)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by exact RawCtxChainReceive.normalResume_rank _ _

/-- Arbitrary original callback effects stay in their order and on the same execution when preparing the receive before its single opening. -/
theorem record_receive_program_split {Send Receive Material Context Plaintext : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (derive : Receive → m (Receive × Material))
    (opening : Opening Send Receive Material Context → m (Option Plaintext))
    (effect : RawCtxChainReceive.Effect Send Receive Material Context) :
    simulateQ (fun | .inl request => derive request | .inr pending => opening pending)
      (RawCtxChainReceive.program effect) = (do
      let prepared ← simulateQ derive (recordReceivePrepare effect)
      match prepared with
      | .inl entry => pure (entry, none)
      | .inr pending => do
        let reply ← opening pending
        pure (RawCtxChainReceive.normalFinish pending reply)) := by
  cases effect with
  | rejected entry context =>
    simp only [RawCtxChainReceive.program, recordReceivePrepare, simulateQ_pure, pure_bind]
  | openRequested pending =>
    simp only [RawCtxChainReceive.program, recordReceivePrepare, simulateQ_bind, simulateQ_pure,
      pure_bind, simulateQ_query, OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, id_map]
    rfl
  | kdfRequested pending =>
    simp only [RawCtxChainReceive.program, recordReceivePrepare, simulateQ_bind, simulateQ_query,
      OracleSpec.query, OracleQuery.input_mk, OracleQuery.cont_mk, bind_assoc]
    congr 1
    funext reply
    exact record_receive_program_split derive opening (RawCtxChainReceive.normalResume pending reply)
termination_by RawCtxChainReceive.effectRank effect
decreasing_by exact RawCtxChainReceive.normalResume_rank _ _

/-- The actual complete receive computation uses the SAME reached preparation result before rejection or its original opening/publication. -/
theorem record_receive_split (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext) :
    Records.receive (n := n) (source := source) (P := P) (KemSK := KemSK) entry target context = (do
      let prepared ← simulateQ Records.frameDerive
        (recordReceivePrepare (RawCtxChainReceive.normalBegin entry target context))
      match prepared with
      | .inl rejected => pure (rejected, none)
      | .inr pending => do
        let reply ← Records.receiveOpen pending
        pure (RawCtxChainReceive.normalFinish pending reply)) := by
  unfold Records.receive RawCtxChainReceive.execute Records.receiveLabels
  convert record_receive_program_split
    (Records.frameDerive (n := n) (source := source) (P := P) (KemSK := KemSK))
    (Records.receiveOpen (n := n) (source := source) (P := P) (KemSK := KemSK))
    (RawCtxChainReceive.normalBegin entry target context) using 1
  · congr 1
    funext query
    cases query <;> rfl
  · congr 1
    funext prepared
    cases prepared <;> rfl

/-- The entire original KDF preparation preserves its actual rejected entry/pending opening and full reached local state jointly. -/
theorem record_receive_prepare_view (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (simulateQ Records.derive (recordReceivePrepare effect)).run before =
    (simulateQ (erasedRecordDerive (source := source)) (recordReceivePrepare effect)).run
      (slotView direction position before) :=
  finish_state_program_view (slotView direction position) Records.derive erasedRecordDerive
    (fun chain state => record_derive_view direction position chain state) (recordReceivePrepare effect) before

/-- Every actual step of the complete kept KDF preparation has only its original retained cell queries. -/
theorem erased_record_receive_prepare_queries
    (effect : RawCtxChainReceive.Effect RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : SlotViewType n source P KemSK) :
    ((simulateQ (erasedRecordDerive (source := source)) (recordReceivePrepare effect)).run before).AllQueriesSatisfy RetainedServiceQuery :=
  finish_queries_state RetainedServiceQuery erasedRecordDerive
    (fun chain state => record_derive_queries chain state) (recordReceivePrepare effect) before

/-- The SAME actual original preparation supplies its retained-query fact internally, with no caller execution certificate. -/
theorem record_receive_prepare_queries (direction : Direction) (position : Nat)
    (effect : RawCtxChainReceive.Effect RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) :
    ((simulateQ Records.derive (recordReceivePrepare effect)).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [record_receive_prepare_view]
  exact erased_record_receive_prepare_queries effect (slotView direction position before)

/-- The complete original KDF preparation jointly preserves its actual stage, full local state and random replay data under Fits alone. -/
theorem record_receive_prepare_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (effect : RawCtxChainReceive.Effect RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ Records.derive (recordReceivePrepare effect)).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ (erasedRecordDerive (source := source)) (recordReceivePrepare effect)).run (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop (Prod.map id (slotView direction position))
    _ _ (record_receive_prepare_view direction position effect before)
    (record_receive_prepare_queries direction position effect before) (next, replay)

/-- The SAME actual preparation retains its original class stamp and BOTH counters with the full reached local state. -/
theorem record_receive_prepare_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (effect : RawCtxChainReceive.Effect RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ Records.derive (recordReceivePrepare effect)).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((simulateQ (erasedRecordDerive (source := source)) (recordReceivePrepare effect)).run (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop
    (Prod.map id (slotView direction position)) _ _ (record_receive_prepare_view direction position effect before)
    (record_receive_prepare_queries direction position effect before) (next, replay)

/-- The actual frame KDF callback is the same complete preparation lifted over the unchanged attempted-frame list. -/
theorem record_prepare_frame_lift {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH →ₒ
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot)) A) :
    simulateQ (Records.frameDerive (n := n) (source := source) (P := P) (KemSK := KemSK)) work =
      (StateT.lift (simulateQ Records.derive work) :
        StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames (ServiceM n source P KemSK) A) := by
  change simulateQ (QueryImpl.liftTarget _ (Records.derive (n := n) (source := source) (P := P) (KemSK := KemSK))) work = _
  exact simulateQ_liftTarget _ _

/-- The SAME actual frame preparation retains the incoming attempted-frame list with its original complete reached Word/P state. -/
theorem record_prepare_frames_run {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH →ₒ
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot)) A)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((simulateQ Records.frameDerive work).run frames).run before =
      (fun result => ((result.1, frames), result.2)) <$> (simulateQ Records.derive work).run before := by
  rw [record_prepare_frame_lift]
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordReceivePrepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordReceivePrepare
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_program_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_program_split
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_split
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_receive_prepare_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_receive_prepare_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frame_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frame_lift
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frames_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frames_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_split includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_program_split]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_derive_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_prepare_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frames_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_prepare_frame_lift]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
