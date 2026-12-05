-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureNonLow
/-! The exact raw-to-typed adapter uses its original parsing and result wrappers. Dependent record replies retain their actual prepared arguments, and Finish suffixes use the reached-state length view. -/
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

noncomputable def rawTypedRecordArguments
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (query : RegistrationNativeInterface.Spec.Domain)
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

def RawTypedReplyAt (Kept : Type)
    (arguments : Option (RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)) :
    RegistrationNativeInterface.Spec.Domain → Type
  | .inl coin => RegistrationNativeInterface.Spec.Range (.inl coin)
  | .inr (.create edPin mlPin keyId) => RegistrationNativeInterface.Spec.Range (.inr (.create edPin mlPin keyId))
  | .inr (.bundle owner) => RegistrationNativeInterface.Spec.Range (.inr (.bundle owner))
  | .inr (.accept packet) => RegistrationNativeInterface.Spec.Range (.inr (.accept packet))
  | .inr (.build handle application) => RegistrationNativeInterface.Spec.Range (.inr (.build handle application))
  | .inr (.finish _ _) => Option (Pqxdh.Bytes ⊕ Nat)
  | .inr (.hmac key message) => RegistrationNativeInterface.Spec.Range (.inr (.hmac key message))
  | .inr (.hash bytes) => RegistrationNativeInterface.Spec.Range (.inr (.hash bytes))
  | .inr (.serverSend key plaintext) => RecordWorldReplyAt Kept arguments (.inl (.inl (plaintext, key)))
  | .inr (.serverRaw raw) => RecordWorldReplyAt Kept arguments (.inl (.inr raw))
  | .inr (.beaconSend owner plaintext) => RecordWorldReplyAt Kept arguments (.inr (owner, .inl plaintext))
  | .inr (.beaconRaw owner raw) => RecordWorldReplyAt Kept arguments (.inr (owner, .inr raw))

noncomputable def rawTypedResultView {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (wire : RegistrationNativeWire.Wire)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (before : ObservedSlotState n source P KemSK) :
    (query : RegistrationNativeInterface.Spec.Domain) →
      (RegistrationNativeInterface.Spec.Range query × ObservedSlotState n source P KemSK) →
        (RawTypedReplyAt Kept (rawTypedRecordArguments (source := source) kdf world direction position route frameDecode query
          (slotView direction position before.2)) query × ObservedViewType n source P KemSK)
  | .inl _ => Prod.map id (observedSlotView direction position)
  | .inr (.create _ _ _) => Prod.map id (observedSlotView direction position)
  | .inr (.bundle _) => Prod.map id (observedSlotView direction position)
  | .inr (.accept _) => Prod.map id (observedSlotView direction position)
  | .inr (.build _ _) => Prod.map id (observedSlotView direction position)
  | .inr (.finish owner raw) => fun result =>
      let mapped := typedResultView keep kdf world direction position route frameDecode before
        (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) (.ok result.1, result.2)
      (RegistrationNativeRawAdapter.resultOption mapped.1, mapped.2)
  | .inr (.hmac _ _) => Prod.map id (observedSlotView direction position)
  | .inr (.hash _) => Prod.map id (observedSlotView direction position)
  | .inr (.serverSend key plaintext) => Prod.map (recordTypedReplyViewAt keep (rawTypedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.serverSend key plaintext)) (slotView direction position before.2)) (.inl (.inl (plaintext, key)))) (observedSlotView direction position)
  | .inr (.serverRaw raw) => Prod.map (recordTypedReplyViewAt keep (rawTypedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.serverRaw raw)) (slotView direction position before.2)) (.inl (.inr raw))) (observedSlotView direction position)
  | .inr (.beaconSend owner plaintext) => Prod.map (recordTypedReplyViewAt keep (rawTypedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.beaconSend owner plaintext)) (slotView direction position before.2)) (.inr (owner, .inl plaintext))) (observedSlotView direction position)
  | .inr (.beaconRaw owner raw) => Prod.map (recordTypedReplyViewAt keep (rawTypedRecordArguments (source := source) kdf world direction position route frameDecode (.inr (.beaconRaw owner raw)) (slotView direction position before.2)) (.inr (owner, .inr raw))) (observedSlotView direction position)

noncomputable def erasedRawTypedWork {Kept S : Type} (keep : Pqxdh.Bytes → Kept)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec Kept) (StateT S ProbComp)) (wire : RegistrationNativeWire.Wire)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (before : ObservedViewType n source P KemSK) (replay : S) :
    (query : RegistrationNativeInterface.Spec.Domain) →
      ProbComp ((RawTypedReplyAt Kept
        (rawTypedRecordArguments (source := source) cfg.setup.source world direction position cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before.2) query ×
        ObservedViewType n source P KemSK) × S)
  | .inl coin => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inl coin)
  | .inr (.create edPin mlPin keyId) =>
      match PqxdhDeploymentInterface.parsePin edPin, RegistrationNativeWire.parseMldsaPin mlPin with
      | some edPin, some mlPin =>
          Prod.map (Prod.map RegistrationNativeRawAdapter.resultOption id) id <$>
            erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay
              (.inr (.create edPin mlPin keyId))
      | _, _ => pure ((none, before), replay)
  | .inr (.bundle owner) =>
      Prod.map (Prod.map RegistrationNativeRawAdapter.resultOption id) id <$>
        erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.bundle owner))
  | .inr (.accept raw) =>
      match RegistrationNativeWire.readInit wire raw with
      | none => pure ((none, before), replay)
      | some packet =>
          Prod.map (Prod.map RegistrationNativeRawAdapter.resultOption id) id <$>
            erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.accept packet))
  | .inr (.build handle payload) =>
      Prod.map (Prod.map RegistrationNativeRawAdapter.responseOption id) id <$>
        erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay
          (.inr (.build handle (RegistrationNativeRawAdapter.application payload)))
  | .inr (.finish owner raw) =>
      Prod.map (Prod.map RegistrationNativeRawAdapter.resultOption id) id <$>
        erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw)))
  | .inr (.hmac key message) => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.hmac key message))
  | .inr (.hash bytes) => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.hash bytes))
  | .inr (.serverSend key plaintext) => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.serverSend key plaintext))
  | .inr (.serverRaw raw) => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.serverRaw raw))
  | .inr (.beaconSend owner plaintext) => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.beaconSend owner plaintext))
  | .inr (.beaconRaw owner raw) => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay (.inr (.beaconRaw owner raw))


theorem raw_finish_result_map {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (wire : RegistrationNativeWire.Wire)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (route : RawCtxServerRouting.SenderDecoder)
    (frameDecode : RawCtxReceive.FrameDecoder) (before : ObservedSlotState n source P KemSK)
    (owner : Nat) (raw : Pqxdh.Bytes) (reply : RustM (Option Pqxdh.Bytes))
    (reached : ObservedSlotState n source P KemSK) :
    rawTypedResultView keep wire kdf world direction position route frameDecode before (.inr (.finish owner raw))
      (RegistrationNativeRawAdapter.resultOption reply, reached) =
      Prod.map RegistrationNativeRawAdapter.resultOption id
        (typedResultView keep kdf world direction position route frameDecode before
          (.inr (.finish owner (RegistrationNativeWire.readResponse wire raw))) (reply, reached)) := by
  cases reply <;> rfl

/-- This LOCAL operational association keeps the original query-indexed result carriers explicit. -/
theorem low_raw_adapter_step (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    HEq (simulateQ (RegistrationNativeRawAdapter.adapter wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))
      (RegistrationNativeRawAdapter.adapter wire (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)) := by
  rcases query with query | refused
  · rcases query with coin | command
    · exact heq_of_eq (simulateQ_spec_query _ _)
    · exact heq_of_eq (simulateQ_spec_query _ _)
  · cases refused <;> exact heq_of_eq (simulateQ_spec_query _ _)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedRecordArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedRecordArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RawTypedReplyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.RawTypedReplyAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedResultView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedResultView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRawTypedWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRawTypedWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_result_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.raw_finish_result_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_raw_adapter_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_raw_adapter_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedRecordArguments includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordPublicArguments]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.rawTypedResultView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordTypedReplyViewAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typedResultView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedRawTypedWork includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedTypedWork,
  BeaconcryptCore.Computational.RegistrationNativeRawAdapter.resultOption,
  BeaconcryptCore.Computational.RegistrationNativeRawAdapter.responseOption]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.low_raw_adapter_step includes [
  simulateQ_spec_query]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
