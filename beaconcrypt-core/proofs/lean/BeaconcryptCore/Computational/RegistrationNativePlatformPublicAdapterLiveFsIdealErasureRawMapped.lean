-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRawMap
/-! Intermediate pointwise return-map compatibility transports one actual typed query through both compilers. Actual raw branch endpoints must supply this pure function equation internally. -/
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

/-- LOCAL intermediate: the compatibility argument is a pure return-map identity, supplied by actual constructors at final endpoints. -/
theorem raw_mapped_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (wire : RegistrationNativeWire.Wire) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (nativeQuery : RegistrationNativeInterface.Spec.Domain) (typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)
    (post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery)
    (erasedPost :
      TypedReplyAt Kept
        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
      RawTypedReplyAt Kept
        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery)
    (commute : ∀ reply (reached : ObservedSlotState n source P KemSK),
      rawTypedResultView keep wire cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery (post reply, reached) =
      Prod.map erasedPost id
        (typedResultView keep cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery (reply, reached))) :
    Prod.map
      (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
            (post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery :
              OracleComp RegistrationNativeRawAdapter.TypedSpec _))) before))).run (next, replay) =
      Prod.map (Prod.map erasedPost id) id <$>
        erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
          (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) typedQuery := by
  have joined := congrArg (fun output => Prod.map (Prod.map erasedPost id) id <$> output)
    (typed_all_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay)
  rw [raw_typed_query_map, raw_service_map, Functor.map_map]
  rw [Functor.map_map] at joined
  dsimp only [Function.comp_def, Prod.map, id_eq] at joined ⊢
  simp only [commute]
  dsimp only [Prod.map, id_eq]
  exact joined

/-- LOCAL intermediate: the compatibility argument is a pure return-map identity, supplied by actual constructors at final endpoints. -/
theorem raw_mapped_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (wire : RegistrationNativeWire.Wire) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (nativeQuery : RegistrationNativeInterface.Spec.Domain) (typedQuery : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))
    (post : RegistrationNativeRawAdapter.TypedSpec.Range typedQuery → RegistrationNativeInterface.Spec.Range nativeQuery)
    (erasedPost :
      TypedReplyAt Kept
        (typedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead typedQuery (slotView direction position before.2)) typedQuery →
      RawTypedReplyAt Kept
        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead nativeQuery (slotView direction position before.2)) nativeQuery)
    (commute : ∀ reply (reached : ObservedSlotState n source P KemSK),
      rawTypedResultView keep wire cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery (post reply, reached) =
      Prod.map erasedPost id
        (typedResultView keep cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before typedQuery (reply, reached))) :
    Prod.map
      (rawTypedResultView keep wire cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before nativeQuery)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          (StateT.run (simulateQ (Commands.typedQueries cfg rootIndex exposed)
            (post <$> (RegistrationNativeRawAdapter.TypedSpec.query typedQuery :
              OracleComp RegistrationNativeRawAdapter.TypedSpec _))) before))).run (next, replay) =
      Prod.map (Prod.map erasedPost id) id <$>
        erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
          (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) typedQuery := by
  have joined := congrArg (fun output => Prod.map (Prod.map erasedPost id) id <$> output)
    (typed_all_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop typedQuery before next replay)
  rw [raw_typed_query_map, raw_service_map_stamped, Functor.map_map]
  rw [Functor.map_map] at joined
  dsimp only [Function.comp_def, Prod.map, id_eq] at joined ⊢
  simp only [commute]
  dsimp only [Prod.map, id_eq]
  exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_typed_query_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_mapped_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_typed_query_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_service_map_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
