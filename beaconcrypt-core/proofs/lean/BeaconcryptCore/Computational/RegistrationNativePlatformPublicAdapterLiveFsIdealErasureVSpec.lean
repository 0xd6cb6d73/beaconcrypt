-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureLowDispatch
/-! Complete original four-class Word VSpec dispatch through both compilers, preserving the SAME full joint result and replay. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService

noncomputable def vRecordArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (direction : Direction) (position : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder) :
    VQuery → SlotViewType n source P KemSK → Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
  | .low _ query, before => rawTypedRecordArguments (source := source) kdf world direction position route frameDecode
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) before
  | _, _ => none

/-- The original public view/read/KEM reply carriers are retained; only actual low replies use the dependent erasure map. -/
def VReplyAt (Kept : Type) (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    VQuery → Type
  | .view => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle
  | .low _ query => LowReplyAt Kept arguments query × List (Option CellService.Handle)
  | .read _ _ => RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK
  | .kem _ => Option KemSK

noncomputable def vResultView {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (direction : Direction) (position : Nat)
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (before : State n source P KemSK) :
    (query : VQuery) →
      ((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK) →
      (VReplyAt (source := source) (KemSK := KemSK) Kept
        (vRecordArguments (source := source) kdf world direction position route frameDecode query (slotView direction position before)) query ×
        SlotViewType n source P KemSK)
  | .view => Prod.map id (slotView direction position)
  | .low _ query => lowResultView keep kdf world direction position route frameDecode before query
  | .read _ _ => Prod.map id (slotView direction position)
  | .kem _ => Prod.map id (slotView direction position)

/-- Complete original VSpec model with the actual low exposure and arbitrary original transcript/request. -/
noncomputable def erasedVWork {Kept S : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (before : SlotViewType n source P KemSK) (replay : S) :
    (query : VQuery) →
      ProbComp ((VReplyAt (source := source) (KemSK := KemSK) Kept
        (vRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before) query × SlotViewType n source P KemSK) × S)
  | .view => erasedServiceWork keep handler cfg.setup.source world stop direction position
      (erasedViewWord (source := source)) before replay
  | .low parsed query => erasedLowWork keep handler cfg rootIndex world stop direction position parsed before replay query
  | .read transcript request => erasedServiceWork keep handler cfg.setup.source world stop direction position
      (erasedReadWord (source := source) cfg.created cfg.credential target transcript request) before replay
  | .kem handle => erasedServiceWork keep handler cfg.setup.source world stop direction position
      (erasedReadKem (source := source) cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle) before replay

theorem v_all_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (query : VQuery) (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (vResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run before))).run (next, replay) =
      erasedVWork keep (erasedKnownReduction keep decode crypto) cfg rootIndex target world stop direction position
        (slotView direction position before) (next, replay.1, receiveView keep replay.2) query := by
  cases query with
  | view => exact nonlow_view_compiled keep cfg rootIndex target direction position fits decode crypto world stop before next replay
  | low parsed query => exact low_compiled keep cfg rootIndex direction position fits decode crypto world stop parsed query before next replay
  | read transcript request => exact nonlow_read_compiled keep cfg rootIndex target direction position fits decode crypto world stop transcript request before next replay
  | kem handle => exact nonlow_kem_compiled keep cfg rootIndex target direction position fits decode crypto world stop handle before next replay

theorem v_all_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (rootIndex : Nat)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (world : CellService.World) (stop : Direction → Nat)
    (query : VQuery) (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (vResultView keep cfg.setup.source world direction position cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before query)
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((wordQueries cfg rootIndex target query).run before))).run (next, replay) =
      erasedVWork keep (erasedStampedKnownReduction keep stamp decode crypto) cfg rootIndex target world stop direction position
        (slotView direction position before) (next, replay.1, replay.2.1, receiveView keep replay.2.2) query := by
  cases query with
  | view => exact nonlow_view_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop before next replay
  | low parsed query => exact low_compiled_stamped keep stamp respects cfg rootIndex direction position fits decode crypto world stop parsed query before next replay
  | read transcript request => exact nonlow_read_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop transcript request before next replay
  | kem handle => exact nonlow_kem_compiled_stamped keep stamp respects cfg rootIndex target direction position fits decode crypto world stop handle before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vRecordArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vRecordArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.VReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.VReplyAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vResultView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vResultView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedVWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedVWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vRecordArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedRecordArguments]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.vResultView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lowResultView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedVWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedLowWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedServiceWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedReadKem]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.v_all_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_view_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_read_compiled_stamped,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.nonlow_kem_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
