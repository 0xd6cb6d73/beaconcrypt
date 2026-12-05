-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedCreate
/-! Every actual typed command compiles to the complete dependent erased typed model, retaining one full result, ordered observations, reached state, counters and replay. -/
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

theorem typed_all_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed query).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) query := by
  rcases query with coin | command
  · exact typed_coins_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop coin before next replay
  · cases command with
    | create edPin mlPin keyId =>
      exact typed_create_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop edPin mlPin keyId before next replay
    | bundle owner =>
      exact typed_bundle_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop owner before next replay
    | accept packet =>
      exact typed_accept_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop packet before next replay
    | build handle application =>
      exact typed_build_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop handle application before next replay
    | finish owner packet =>
      exact typed_finish_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop owner packet before next replay
    | hmac key message =>
      exact typed_hmac_work_compiled keep cfg rootIndex exposed direction position decode crypto world stop key message before next replay
    | hash bytes =>
      exact typed_hash_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop bytes before next replay
    | serverSend key plaintext =>
      exact typed_records_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop (.inl (.inl (plaintext, key))) before next replay
    | serverRaw raw =>
      exact typed_records_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop (.inl (.inr raw)) before next replay
    | beaconSend owner plaintext =>
      exact typed_records_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop (.inr (owner, .inl plaintext)) before next replay
    | beaconRaw owner raw =>
      exact typed_records_compiled keep cfg rootIndex exposed direction position fits decode crypto world stop (.inr (owner, .inr raw)) before next replay

theorem typed_all_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed query).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) query := by
  rcases query with coin | command
  · exact typed_coins_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop coin before next replay
  · cases command with
    | create edPin mlPin keyId =>
      exact typed_create_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop edPin mlPin keyId before next replay
    | bundle owner =>
      exact typed_bundle_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop owner before next replay
    | accept packet =>
      exact typed_accept_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop packet before next replay
    | build handle application =>
      exact typed_build_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop handle application before next replay
    | finish owner packet =>
      exact typed_finish_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop owner packet before next replay
    | hmac key message =>
      exact typed_hmac_work_compiled_stamped keep stamp cfg rootIndex exposed direction position decode crypto world stop key message before next replay
    | hash bytes =>
      exact typed_hash_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop bytes before next replay
    | serverSend key plaintext =>
      exact typed_records_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop (.inl (.inl (plaintext, key))) before next replay
    | serverRaw raw =>
      exact typed_records_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop (.inl (.inr raw)) before next replay
    | beaconSend owner plaintext =>
      exact typed_records_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop (.inr (owner, .inl plaintext)) before next replay
    | beaconRaw owner raw =>
      exact typed_records_compiled_stamped keep stamp respects cfg rootIndex exposed direction position fits decode crypto world stop (.inr (owner, .inr raw)) before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_work_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_records_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_all_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_coins_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_create_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_bundle_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_build_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_work_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hash_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_records_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
