-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureTypedMapped
/-! The original observed Accept and Finish commands join the complete typed erased work with SAME ordered observations, reached state and replay. Finish retains its actual reached-state bytes-or-length projection. -/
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

theorem typed_accept_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (packet : registration.InitPacket) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.accept packet)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.accept packet)) := by
  exact observed_accept_compiled cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration keep decode crypto cfg.setup.source world stop
    direction position fits rootIndex packet before next replay

theorem typed_accept_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (packet : registration.InitPacket) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.accept packet)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.accept packet)) := by
  exact observed_accept_compiled_stamped cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration keep stamp respects decode crypto cfg.setup.source world stop
    direction position fits rootIndex packet before next replay

theorem typed_finish_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : Nat) (packet : Option registration.ResponsePacket) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.finish owner packet)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.finish owner packet))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, receiveView keep replay.2) (.inr (.finish owner packet)) := by
  exact finish_observed_compiled keep decode crypto cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    exposed world stop direction position rootIndex owner fits packet before next replay

theorem typed_finish_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (fits : Fits keep direction position) (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (owner : Nat) (packet : Option registration.ResponsePacket) (before : ObservedSlotState n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.finish owner packet)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.finish owner packet))).run before))).run (next, replay) =
      erasedTypedWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex exposed world stop direction position
        (observedSlotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) (.inr (.finish owner packet)) := by
  exact finish_observed_compiled_stamped keep stamp respects decode crypto cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    exposed world stop direction position rootIndex owner fits packet before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_accept_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observed_accept_compiled_stamped]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_finish_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_observed_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
