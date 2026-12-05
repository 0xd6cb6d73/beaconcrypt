-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRawAll
/-! Original low query reply carriers, ordered observations and exact native-adapter state rejoin. -/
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
variable {I : Type} {base : OracleSpec I}

/-- The original public and refused low reply carriers agree at each actual query constructor. -/
def lowNativeReply (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query →
      RegistrationNativeInterface.Spec.Range (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) := by
  cases query with
  | inl publicQuery =>
      cases publicQuery with
      | inl coin => exact id
      | inr command => exact id
  | inr refused => cases refused <;> exact id

abbrev LowReplyAt (Kept : Type)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :=
  RawTypedReplyAt Kept arguments (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)

/-- Rejoin the actual ordered observations around the SAME reached projected state. -/
noncomputable def lowResultView {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (before : State n source P KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) × State n source P KemSK) :
    (LowReplyAt Kept (rawTypedRecordArguments (source := source) kdf world direction position route frameDecode
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) (slotView direction position before)) query ×
      List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) × SlotViewType n source P KemSK :=
  let mapped := rawTypedResultView keep RegistrationNativeConcreteCodec.wire kdf world direction position route frameDecode
    ([], before) (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)
    (lowNativeReply query result.1.1, result.1.2, result.2)
  ((mapped.1, mapped.2.1), mapped.2.2)

/-- The erased low model uses exposure from the ORIGINAL parsed index/query and starts observations empty. -/
noncomputable def erasedLowWork {Kept S : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (parsed : Nat) (before : SlotViewType n source P KemSK) (replay : S)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    ProbComp (((LowReplyAt Kept (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) before) query ×
      List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)) × SlotViewType n source P KemSK) × S) :=
  Prod.map (fun result => ((result.1, result.2.1), result.2.2)) id <$>
    erasedRawTypedWork keep handler RegistrationNativeConcreteCodec.wire cfg rootIndex
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query))))
      world stop direction position ([], before) replay
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)

/-- Unconditional original low-source reassociation at the actual query; no caller source equation is required. -/
theorem low_native_run
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) :
    (fun result => (lowNativeReply query result.1.1, result.1.2, result.2)) <$>
      (Commands.lowQueries cfg rootIndex parsed query).run before =
    (simulateQ (Commands.typedQueries cfg rootIndex
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
      (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query))).run ([], before) := by
  change (fun result => (lowNativeReply query result.1.1, result.1.2, result.2)) <$>
    ((fun result => ((result.1, result.2.1), result.2.2)) <$>
      (simulateQ (Commands.typedQueries cfg rootIndex
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
          (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
          (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))).run ([], before)) = _
  rw [Functor.map_map]
  have step := low_raw_adapter_step RegistrationNativeConcreteCodec.wire query
  cases query with
  | inl publicQuery =>
      cases publicQuery with
      | inl coin =>
          rw [eq_of_heq step]
          change id <$> _ = _
          exact id_map _
      | inr command =>
          cases command <;>
            rw [eq_of_heq step] <;>
            change id <$> _ = _ <;>
            exact id_map _
  | inr refused =>
      cases refused <;>
        rw [eq_of_heq step] <;>
        change id <$> _ = _ <;>
        exact id_map _

theorem low_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (lowResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.lowQueries cfg rootIndex parsed query).run before))).run (next, replay) =
      erasedLowWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex world stop direction position parsed
        (slotView direction position before) (next, replay.1, receiveView keep replay.2) query := by
  let rejoin (result : LowReplyAt Kept
      (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) (slotView direction position before)) query ×
      ObservedViewType n source P KemSK) := ((result.1, result.2.1), result.2.2)
  have joined := congrArg (fun output => Prod.map rejoin id <$> output)
    (raw_all_compiled keep cfg rootIndex
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query))))
      direction position fits RegistrationNativeConcreteCodec.wire decode crypto world stop
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) ([], before) next replay)
  rw [← low_native_run cfg rootIndex parsed query before] at joined
  rw [raw_service_map, Functor.map_map, Functor.map_map] at joined
  dsimp only [rejoin, lowResultView, erasedLowWork, observedSlotView, Function.comp_def, Prod.map, id_eq] at joined ⊢
  exact joined

theorem low_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (lowResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.lowQueries cfg rootIndex parsed query).run before))).run (next, replay) =
      erasedLowWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex world stop direction position parsed
        (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) query := by
  let rejoin (result : LowReplyAt Kept
      (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) (slotView direction position before)) query ×
      ObservedViewType n source P KemSK) := ((result.1, result.2.1), result.2.2)
  have joined := congrArg (fun output => Prod.map rejoin id <$> output)
    (raw_all_compiled_stamped keep stamp respects cfg rootIndex
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query))))
      direction position fits RegistrationNativeConcreteCodec.wire decode crypto world stop
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) ([], before) next replay)
  rw [← low_native_run cfg rootIndex parsed query before] at joined
  rw [raw_service_map_stamped, Functor.map_map, Functor.map_map] at joined
  dsimp only [rejoin, lowResultView, erasedLowWork, observedSlotView, Function.comp_def, Prod.map, id_eq] at joined ⊢
  exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowNativeReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowNativeReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.LowReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.LowReplyAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowResultView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowResultView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_native_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowResultView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedResultView,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowNativeReply]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRawTypedWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_native_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_raw_adapter_step,
  id_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_native_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_all_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_native_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
