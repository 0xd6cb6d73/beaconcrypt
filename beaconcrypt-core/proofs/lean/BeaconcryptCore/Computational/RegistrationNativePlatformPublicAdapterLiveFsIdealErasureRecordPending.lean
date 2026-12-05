-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordReply
/-! The actual pending receive callback computes its opening arguments from the original pending getter. Absent arguments reject without opening; present arguments retain the exact whole selected plaintext or literal known reply, both metadata fields, incoming attempted frames and the same reached local Word/P state. -/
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

/-- The actual optional argument getter determines the reply type; absence retains the original optional decrypted carrier. -/
def RecordOpenResultAt (Kept : Type) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) → Type
  | none => Option RawCtxWholeOwner.Decrypted
  | some input => Option (RecordDecrypted Kept input.material)

/-- Only a present selected opening maps whole plaintext, with the original None/known reply kept verbatim. -/
def recordOpenReplyViewAt {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    Option RawCtxWholeOwner.Decrypted → RecordOpenResultAt Kept arguments :=
  match arguments with
  | none => id
  | some input => Option.map (recordDecryptedView keep input.material)

/-- The actual absent/present pending getter runs internally and introduces no caller argument or admission promise. -/
noncomputable def erasedRecordReceiveOpen {Kept : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)))
      (RecordOpenResultAt Kept (Records.recordArguments pending)) :=
  match Records.recordArguments pending with
  | none => pure none
  | some input => erasedRecordDecrypted input

/-- The complete actual pending raw callback retains rejection, exact reply metadata, incoming frames and full reached local state jointly. -/
theorem record_receive_open_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (Prod.map (Prod.map (recordOpenReplyViewAt keep (Records.recordArguments pending)) id) (slotView direction position))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.receiveOpen pending).run frames).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      (((erasedRecordReceiveOpen (source := source) pending).run frames).run (slotView direction position before))).run
        (next, replay.1, receiveView keep replay.2) := by
  unfold Records.receiveOpen erasedRecordReceiveOpen
  cases arguments : Records.recordArguments pending with
  | none =>
    simp only [recordOpenReplyViewAt, StateT.run]
    rfl
  | some input =>
    simpa only [recordOpenReplyViewAt, RecordOpenResultAt] using
      record_decrypted_opening_compiled keep direction position fits decode crypto kdf world stop input frames before next replay

/-- The SAME actual absent/present pending callback retains the approved class stamp and BOTH original counters jointly. -/
theorem record_receive_open_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK)
    (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (Prod.map (Prod.map (recordOpenReplyViewAt keep (Records.recordArguments pending)) id) (slotView direction position))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((Records.receiveOpen pending).run frames).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      (((erasedRecordReceiveOpen (source := source) pending).run frames).run (slotView direction position before))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2) := by
  unfold Records.receiveOpen erasedRecordReceiveOpen
  cases arguments : Records.recordArguments pending with
  | none =>
    simp only [recordOpenReplyViewAt, StateT.run]
    rfl
  | some input =>
    simpa only [recordOpenReplyViewAt, RecordOpenResultAt] using
      record_decrypted_opening_compiled_stamped keep stamp respects direction position fits decode crypto kdf world stop input frames before next replay

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOpenResultAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RecordOpenResultAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpenReplyViewAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordOpenReplyViewAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordReceiveOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordReceiveOpen
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordReceiveOpen includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordArguments,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRecordDecrypted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_receive_open_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_decrypted_opening_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
