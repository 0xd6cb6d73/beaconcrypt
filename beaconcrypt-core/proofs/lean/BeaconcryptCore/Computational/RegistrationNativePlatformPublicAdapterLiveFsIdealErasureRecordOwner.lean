-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordDispatch
/-! The actual send owner preserves its original empty guard and complete send result, publishing exactly the reached kernel while retaining all other owner fields and raw-attempt accounting. Optional encrypted reply, frames and full charged local state remain joint. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

/-- The kept actual send owner keeps empty plaintext unchanged and otherwise publishes only the original reached kernel. -/
noncomputable def erasedRecordSendOwner
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    OracleComp ServiceSpec (((Option RawCtxSourceSend.Encrypted × Records.RecordOwner Metadata) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × SlotViewType n source P KemSK) :=
  if plaintext.isEmpty then pure (((none, owner), frames), before) else
  (fun result => (((result.1.1.2, {owner with kernel := result.1.1.1}), result.1.2), result.2)) <$>
    (((erasedRecordSend RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve owner.kernel
      ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩).run frames).run before)

/-- The literal original outer send step preserves the inner complete send program and its real effects. -/
theorem record_send_owner_step
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata) :
    (RawCtxChainOwner.sendOwner (Records.ownerCalls (n := n) (source := source) (KemSK := KemSK) reserve) sender plaintext).run owner =
    (if plaintext.isEmpty then pure (none, owner) else
      (fun result => (result.2, {owner with kernel := result.1})) <$>
        Records.send RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve owner.kernel
          ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩) := by
  unfold RawCtxChainOwner.sendOwner Records.ownerCalls
  simp only [bind_pure_comp]
  rfl

/-- The actual send owner preserves SAME optional encrypted reply/owner/ALL Frames/full reached Word/P, including empty input and seal/writer failure. -/
theorem record_send_owner_view (direction : Direction) (position : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      ((((RawCtxChainOwner.sendOwner (Records.ownerCalls reserve) sender plaintext).run owner).run frames).run before) =
    erasedRecordSendOwner (source := source) reserve sender plaintext owner frames (slotView direction position before) := by
  by_cases empty : plaintext.isEmpty
  · simp [record_send_owner_step, erasedRecordSendOwner, empty, Prod.map]
  · have law := record_send_view direction position RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      reserve owner.kernel ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ frames before
    have mapped := congrArg (Functor.map (fun result =>
      (((result.1.1.2, {owner with kernel := result.1.1.1}), result.1.2), result.2))) law
    simpa [record_send_owner_step, erasedRecordSendOwner, empty, StateT.run_map,
      Functor.map_map, Function.comp_def, Prod.map] using mapped

/-- The kept original send owner supplies its retained-query fact internally on that SAME complete-send result. -/
theorem erased_record_send_owner_queries
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (erasedRecordSendOwner (source := source) reserve sender plaintext owner frames before).AllQueriesSatisfy RetainedServiceQuery := by
  unfold erasedRecordSendOwner
  split_ifs
  · exact allQueriesSatisfy_pure _ _
  · apply (finish_queries_map_iff RetainedServiceQuery _ _).mpr
    exact erased_record_send_queries RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve
      owner.kernel ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ frames before

/-- The actual send owner supplies its original retained-query restriction from the SAME full-state view. -/
theorem record_send_owner_queries (direction : Direction) (position : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    ((((RawCtxChainOwner.sendOwner (Records.ownerCalls reserve) sender plaintext).run owner).run frames).run before).AllQueriesSatisfy RetainedServiceQuery := by
  apply (finish_queries_map_iff RetainedServiceQuery (Prod.map id (slotView direction position)) _).mp
  rw [record_send_owner_view]
  exact erased_record_send_owner_queries reserve sender plaintext owner frames (slotView direction position before)

/-- The complete actual send owner preserves its optional encrypted reply/reached owner/ALL Frames/full charged state and replay/counters under Fits alone. -/
theorem record_send_owner_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((RawCtxChainOwner.sendOwner (Records.ownerCalls reserve) sender plaintext).run owner).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (erasedRecordSendOwner (source := source) reserve sender plaintext owner frames (slotView direction position before))))).run
      (next, replay.1, receiveView keep replay.2) :=
  finish_prefix_compiled keep fits decode crypto kdf world stop (Prod.map id (slotView direction position))
    _ _ (record_send_owner_view direction position reserve sender plaintext owner frames before)
    (record_send_owner_queries direction position reserve sender plaintext owner frames before) (next, replay)

/-- The SAME actual send owner preserves the approved stamp, BOTH counters and empty/exhausted/failed/successful result jointly. -/
theorem record_send_owner_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : Records.RecordOwner Metadata)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((((RawCtxChainOwner.sendOwner (Records.ownerCalls reserve) sender plaintext).run owner).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (erasedRecordSendOwner (source := source) reserve sender plaintext owner frames (slotView direction position before))))).run
      (next, replay.1, replay.2.1, receiveView keep replay.2.2) :=
  finish_prefix_compiled_stamped keep fits stamp respects decode crypto kdf world stop
    (Prod.map id (slotView direction position)) _ _ (record_send_owner_view direction position reserve sender plaintext owner frames before)
    (record_send_owner_queries direction position reserve sender plaintext owner frames before) (next, replay)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordSendOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_owner_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_owner_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_owner_queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_record_send_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_queries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_owner_queries]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
