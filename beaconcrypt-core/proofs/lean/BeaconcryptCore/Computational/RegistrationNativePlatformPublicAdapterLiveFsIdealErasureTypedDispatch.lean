-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordTyped
/-! Whole typed dispatch classifies the original four Records commands from their actual input, retaining the internally computed physical reply arguments. Other typed commands retain their existing separate component APIs. -/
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

/-- Actual typed Records arguments are computed from the exact command and entering slot view; non-Records commands carry no Records-opening argument. -/
noncomputable def typedRecordArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : SlotViewType n source P KemSK) :
    Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :=
  match query with
  | .inr (.serverSend key plaintext) => recordPublicArguments (source := source) kdf world direction position route frameDecode
      (.inl (.inl (plaintext, key))) before
  | .inr (.serverRaw raw) => recordPublicArguments (source := source) kdf world direction position route frameDecode
      (.inl (.inr raw)) before
  | .inr (.beaconSend owner plaintext) => recordPublicArguments (source := source) kdf world direction position route frameDecode
      (.inr (owner, .inl plaintext)) before
  | .inr (.beaconRaw owner raw) => recordPublicArguments (source := source) kdf world direction position route frameDecode
      (.inr (owner, .inr raw)) before
  | _ => none

/-- The actual four-command embedding preserves its internally computed Records arguments. -/
theorem typed_record_arguments_command
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : SlotViewType n source P KemSK) :
    typedRecordArguments (source := source) kdf world direction position route frameDecode (recordTypedCommand query) before =
      recordPublicArguments (source := source) kdf world direction position route frameDecode query before := by
  cases query with
  | inl serverQuery =>
    cases serverQuery with
    | inl input =>
      rcases input with ⟨plaintext, key⟩
      rfl
    | inr raw => rfl
  | inr ownerQuery =>
    rcases ownerQuery with ⟨owner, ownerQuery⟩
    cases ownerQuery <;> rfl

/-- Actual typed reply carrier: Finish has its existing bytes-or-length result; Records use their computed opening argument; other original commands retain their reply carrier. -/
def TypedReplyAt (Kept : Type)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    RegistrationNativeRawAdapter.TypedSpec.Domain → Type
  | .inl coin => RegistrationNativeRawAdapter.TypedSpec.Range (.inl coin)
  | .inr (.create edPin mlPin keyId) => RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.create edPin mlPin keyId))
  | .inr (.bundle owner) => RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.bundle owner))
  | .inr (.accept packet) => RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.accept packet))
  | .inr (.build handle application) => RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application))
  | .inr (.finish _ _) => RustM (Option (Pqxdh.Bytes ⊕ Nat))
  | .inr (.hmac key message) => RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.hmac key message))
  | .inr (.hash bytes) => RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.hash bytes))
  | .inr (.serverSend key plaintext) => RecordWorldReplyAt Kept arguments (.inl (.inl (plaintext, key)))
  | .inr (.serverRaw raw) => RecordWorldReplyAt Kept arguments (.inl (.inr raw))
  | .inr (.beaconSend owner plaintext) => RecordWorldReplyAt Kept arguments (.inr (owner, .inl plaintext))
  | .inr (.beaconRaw owner raw) => RecordWorldReplyAt Kept arguments (.inr (owner, .inr raw))

/-- The ORIGINAL typed result view uses SAME reached state for Finish erasure and every returned state, with actual entering Records arguments and Finish owner lookup. -/
noncomputable def typedResultView {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (before : ObservedSlotState n source P KemSK) :
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) →
      (RegistrationNativeRawAdapter.TypedSpec.Range query × ObservedSlotState n source P KemSK) →
        (TypedReplyAt Kept (typedRecordArguments (source := source) kdf world direction position route frameDecode query
          (slotView direction position before.2)) query × ObservedViewType n source P KemSK)
  | .inl _ => Prod.map id (observedSlotView direction position)
  | .inr (.create _ _ _) => Prod.map id (observedSlotView direction position)
  | .inr (.bundle _) => Prod.map id (observedSlotView direction position)
  | .inr (.accept _) => Prod.map id (observedSlotView direction position)
  | .inr (.build _ _) => Prod.map id (observedSlotView direction position)
  | .inr (.finish owner _) => projectObservedFinish direction position (finishOwnerAddress owner before.2.1.1.beacons)
  | .inr (.hmac _ _) => Prod.map id (observedSlotView direction position)
  | .inr (.hash _) => Prod.map id (observedSlotView direction position)
  | .inr (.serverSend key plaintext) => Prod.map (recordTypedReplyViewAt keep (typedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.serverSend key plaintext)) (slotView direction position before.2)) (.inl (.inl (plaintext, key)))) (observedSlotView direction position)
  | .inr (.serverRaw raw) => Prod.map (recordTypedReplyViewAt keep (typedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.serverRaw raw)) (slotView direction position before.2)) (.inl (.inr raw))) (observedSlotView direction position)
  | .inr (.beaconSend owner plaintext) => Prod.map (recordTypedReplyViewAt keep (typedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.beaconSend owner plaintext)) (slotView direction position before.2)) (.inr (owner, .inl plaintext))) (observedSlotView direction position)
  | .inr (.beaconRaw owner raw) => Prod.map (recordTypedReplyViewAt keep (typedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.beaconRaw owner raw)) (slotView direction position before.2)) (.inr (owner, .inr raw))) (observedSlotView direction position)


/-- The actual public-input HMAC branch keeps its SAME complete reached view and replay through the ordinary compiler. -/
theorem typed_hmac_compiled {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : ObservedSlotState n source P KemSK) (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.hmac key message)))
      (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.hmac key message))).run before))).run (next, replay) =
      pure ((cfg.setup.hmac.eval key message, observedSlotView direction position before), (next, replay.1, receiveView keep replay.2)) := by
  have joined := congrArg (fun work =>
    (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay))
    (typed_hmac_view cfg rootIndex exposed direction position key message before)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure'] at joined
  exact joined

/-- The actual public-input HMAC branch keeps its SAME complete reached view and replay through the stamped compiler. -/
theorem typed_hmac_compiled_stamped {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (direction : Direction) (position : Nat)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
    (before : ObservedSlotState n source P KemSK) (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map
      (typedResultView keep cfg.setup.source world direction position cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before
        (.inr (.hmac key message)))
      (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position)
          ((Commands.typedQueries cfg rootIndex exposed (.inr (.hmac key message))).run before))).run (next, replay) =
      pure ((cfg.setup.hmac.eval key message, observedSlotView direction position before), (next, replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have joined := congrArg (fun work =>
    (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep))))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells cfg.setup.source world stop direction position) work)).run (next, replay))
    (typed_hmac_view cfg rootIndex exposed direction position key message before)
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, simulateQ_pure, StateT.run_pure, LawfulMonad.map_pure'] at joined
  exact joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRecordArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRecordArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_record_arguments_command' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_record_arguments_command
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.TypedReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.TypedReplyAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedResultView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedResultView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_compiled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_compiled_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_compiled_stamped

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedRecordArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArguments]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedResultView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projectObservedFinish,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedReplyViewAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.observedSlotView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_compiled includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_compiled_stamped includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_hmac_view]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
