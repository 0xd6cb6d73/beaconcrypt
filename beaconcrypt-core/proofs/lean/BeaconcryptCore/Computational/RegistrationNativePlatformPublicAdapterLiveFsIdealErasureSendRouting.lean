-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureSendPayload
/-! Masked send payload congruence through the original refusal, public routing and reached-state masks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- The two original public send destinations. -/
inductive SendTarget where
  | server (keyId : U64)
  | beacon (owner : Nat)

/-- The original physical record query for a destination and plaintext. -/
def recordSendQuery : SendTarget → Pqxdh.Bytes → PqxdhRecordLiftInterface.RecordQuery
  | .server keyId, plaintext => .inl (.inl (plaintext, keyId))
  | .beacon owner, plaintext => .inr (owner, .inl plaintext)

/-- The original refusal is kept in its fixed encrypted-reply carrier. -/
def recordSendRefusal (n : Nat) (target : SendTarget) (plaintext : Pqxdh.Bytes)
    (shell : CborRecordWorldClient.Shell) : Option (Option RawCtxSourceSend.Encrypted) :=
  match target with
  | .server keyId => CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inl (.inl (plaintext, keyId))))) shell
  | .beacon owner => CborRecordWorldClient.refusal (n := n) (.inr (.inr (.inr (owner, .inl plaintext)))) shell

/-- Refusal examines the exact original payload length and public shell, retaining every other operand. -/
theorem record_send_refusal_length (n : Nat) (target : SendTarget) (left right : Pqxdh.Bytes)
    (lengths : left.length = right.length) (shell : CborRecordWorldClient.Shell) :
    recordSendRefusal n target left shell = recordSendRefusal n target right shell := by
  cases target <;> simp only [recordSendRefusal, CborRecordWorldClient.refusal, lengths]
  all_goals rfl

/-- The original physical dispatcher, in its fixed send reply carrier. -/
noncomputable def erasedSendWorld {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec K) (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
  match target with
  | .server keyId => erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inl (.inl (plaintext, keyId))) before
  | .beacon owner => erasedRecordWorld (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inr (owner, .inl plaintext)) before

/-- The original refusal-guarded work, in its fixed send reply carrier. -/
noncomputable def erasedSendGuarded {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec K) (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
  match target with
  | .server keyId => erasedRecordGuarded (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inl (.inl (plaintext, keyId))) before
  | .beacon owner => erasedRecordGuarded (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inr (owner, .inl plaintext)) before

/-- The original reached-state finish mask, in its fixed send reply carrier. -/
noncomputable def erasedSendFinished {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec K) (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
  match target with
  | .server keyId => erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inl (.inl (plaintext, keyId))) before
  | .beacon owner => erasedRecordFinished (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inr (owner, .inl plaintext)) before

/-- The original public route and initial mask, in its fixed send reply carrier. -/
noncomputable def erasedSendPublic {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) (before : SlotViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec K) (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
  match target with
  | .server keyId => erasedRecordPublic (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inl (.inl (plaintext, keyId))) before
  | .beacon owner => erasedRecordPublic (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inr (owner, .inl plaintext)) before

/-- Both physical commands have the same masked full-result law. -/
theorem record_world_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedSendWorld (source := source) keep kdf world stop direction position reserve route frameDecode
        target left beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedSendWorld (source := source) keep kdf world stop direction position reserve route frameDecode
        target right beforeWord) next counter (before.1, receiveView keep before.2) := by
  cases target with
  | server keyId =>
      exact record_physical_server_payload_masked keep stamp respects decode crypto kdf world stop
        direction position fits reserve route frameDecode keyId left right same beforeWord next counter before
  | beacon owner =>
      exact record_physical_beacon_payload_masked keep stamp respects decode crypto kdf world stop
        direction position fits reserve frameDecode owner left right same beforeWord next counter before

/-- The original size refusal is handled internally from the kept payload length. -/
theorem record_guarded_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedSendGuarded (source := source) keep kdf world stop direction position reserve route frameDecode
        target left beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedSendGuarded (source := source) keep kdf world stop direction position reserve route frameDecode
        target right beforeWord) next counter (before.1, receiveView keep before.2) := by
  let work (plaintext : Pqxdh.Bytes) : OracleComp (ErasedKnownSpec K)
      (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
    match recordSendRefusal n target plaintext (Records.recordShell beforeWord.1.1.1.world.world) with
    | some reply => pure (reply, beforeWord)
    | none => erasedSendWorld (source := source) keep kdf world stop direction position reserve route frameDecode
        target plaintext beforeWord
  have body (plaintext : Pqxdh.Bytes) :
      erasedSendGuarded (source := source) keep kdf world stop direction position reserve route frameDecode
        target plaintext beforeWord = work plaintext := by
    cases target <;>
      simp only [erasedSendGuarded, erasedRecordGuarded, work, recordSendRefusal, erasedSendWorld,
        recordWorldReplyViewAt, recordServerReplyViewAt, recordOwnerReplyViewAt]
    all_goals split <;> simp_all
    all_goals rfl
  rw [body left, body right]
  have refusal := record_send_refusal_length n target left right (fits_length fits same)
    (Records.recordShell beforeWord.1.1.1.world.world)
  simp only [work, ← refusal]
  cases refused : recordSendRefusal n target left (Records.recordShell beforeWord.1.1.1.world.world) with
  | none =>
      exact record_world_send_payload_masked keep stamp respects decode crypto kdf world stop direction position
        fits reserve route frameDecode target left right same beforeWord next counter before
  | some reply => exact EvalDistEq.refl _

/-- The original finish mask maps the actual reached state on the same joint outcome. -/
theorem record_finished_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedSendFinished (source := source) keep kdf world stop direction position reserve route frameDecode
        target left beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedSendFinished (source := source) keep kdf world stop direction position reserve route frameDecode
        target right beforeWord) next counter (before.1, receiveView keep before.2) := by
  have body (plaintext : Pqxdh.Bytes) :
      erasedSendFinished (source := source) keep kdf world stop direction position reserve route frameDecode
        target plaintext beforeWord =
      (fun result => (result.1, maskViewedSlot (source := source) result.2)) <$>
        erasedSendGuarded (source := source) keep kdf world stop direction position reserve route frameDecode
          target plaintext beforeWord := by
    cases target <;> rfl
  rw [body left, body right, masked_erased_run_map, masked_erased_run_map]
  exact (record_guarded_send_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
    reserve route frameDecode target left right same beforeWord next counter before).map _

/-- Public owner routing and the original initial Native mask are computed internally. -/
theorem record_public_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedSendPublic (source := source) keep kdf world stop direction position reserve route frameDecode
        target left beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedSendPublic (source := source) keep kdf world stop direction position reserve route frameDecode
        target right beforeWord) next counter (before.1, receiveView keep before.2) := by
  cases target with
  | server keyId =>
      change maskedErasedRun keep stamp decode crypto
          (erasedSendFinished (source := source) keep kdf world stop direction position reserve route frameDecode
            (.server keyId) left beforeWord) next counter (before.1, receiveView keep before.2) =ᵈ
        maskedErasedRun keep stamp decode crypto
          (erasedSendFinished (source := source) keep kdf world stop direction position reserve route frameDecode
            (.server keyId) right beforeWord) next counter (before.1, receiveView keep before.2)
      exact record_finished_send_payload_masked keep stamp respects decode crypto kdf world stop direction position
        fits reserve route frameDecode (.server keyId) left right same beforeWord next counter before
  | beacon owner =>
      let work (plaintext : Pqxdh.Bytes) : OracleComp (ErasedKnownSpec K)
          (Option RawCtxSourceSend.Encrypted × SlotViewType n source P KemSK) :=
        match recordViewedFrontendRoute (source := source) beforeWord owner with
        | none => pure (none, maskViewedSlot (source := source) beforeWord)
        | some physicalOwner => erasedSendFinished (source := source) keep kdf world stop direction position reserve
            route frameDecode (.beacon physicalOwner) plaintext (maskViewedSlot (source := source) beforeWord)
      have selected (chosen : Option Nat) (plaintext : Pqxdh.Bytes) :
          erasedRecordPublicAt (source := source) keep kdf world stop direction position reserve route frameDecode
            (.inr (owner, .inl plaintext)) beforeWord chosen =
          (match chosen with
          | none => pure (none, maskViewedSlot (source := source) beforeWord)
          | some physicalOwner => erasedSendFinished (source := source) keep kdf world stop direction position reserve
              route frameDecode (.beacon physicalOwner) plaintext (maskViewedSlot (source := source) beforeWord)) := by
        cases chosen <;> rfl
      have body (plaintext : Pqxdh.Bytes) :
          erasedSendPublic (source := source) keep kdf world stop direction position reserve route frameDecode
            (.beacon owner) plaintext beforeWord = work plaintext :=
        selected (recordViewedFrontendRoute (source := source) beforeWord owner) plaintext
      rw [body left, body right]
      cases chosen : recordViewedFrontendRoute (source := source) beforeWord owner with
      | none =>
          simp only [work, chosen]
          exact EvalDistEq.refl _
      | some physicalOwner =>
          simp only [work, chosen]
          exact record_finished_send_payload_masked keep stamp respects decode crypto kdf world stop direction position
            fits reserve route frameDecode (.beacon physicalOwner) left right same
            (maskViewedSlot (source := source) beforeWord) next counter before

/-- The original observation lift keeps its fixed send reply and actual ordered observations. -/
noncomputable def erasedSendObserved {K : Type} (keep : Pqxdh.Bytes → K)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (plaintext : Pqxdh.Bytes) (before : ObservedViewType n source P KemSK) :
    OracleComp (ErasedKnownSpec K) (Option RawCtxSourceSend.Encrypted × ObservedViewType n source P KemSK) :=
  match target with
  | .server keyId => erasedRecordObserved (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inl (.inl (plaintext, keyId))) before
  | .beacon owner => erasedRecordObserved (source := source) keep kdf world stop direction position reserve route frameDecode
      (.inr (owner, .inl plaintext)) before

/-- Actual typed send commands for the same two public destinations. -/
def recordSendTyped : SendTarget → Pqxdh.Bytes → RegistrationNativeRawAdapter.TypedSpec.Domain
  | .server keyId, plaintext => .inr (.serverSend keyId plaintext)
  | .beacon owner, plaintext => .inr (.beaconSend owner plaintext)

/-- The actual typed interpreter, with its send result kept in one fixed carrier. -/
noncomputable def erasedTypedSend {K S : Type} (keep : Pqxdh.Bytes → K)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (handler : QueryImpl (ErasedKnownSpec K) (StateT S ProbComp))
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (target : SendTarget) (plaintext : Pqxdh.Bytes)
    (before : ObservedViewType n source P KemSK) (replay : S) :
    ProbComp ((Option RawCtxSourceSend.Encrypted × ObservedViewType n source P KemSK) × S) :=
  match target with
  | .server keyId => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay
      (.inr (.serverSend keyId plaintext))
  | .beacon owner => erasedTypedWork keep handler cfg rootIndex exposed world stop direction position before replay
      (.inr (.beaconSend owner plaintext))

/-- Ordered observations remain jointly associated with the same masked public send result. -/
theorem record_observed_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (frameDecode : RawCtxReceive.FrameDecoder)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (observations : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (beforeWord : SlotViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskedErasedRun keep stamp decode crypto
      (erasedSendObserved (source := source) keep kdf world stop direction position reserve route frameDecode
        target left (observations, beforeWord)) next counter (before.1, receiveView keep before.2) =ᵈ
    maskedErasedRun keep stamp decode crypto
      (erasedSendObserved (source := source) keep kdf world stop direction position reserve route frameDecode
        target right (observations, beforeWord)) next counter (before.1, receiveView keep before.2) := by
  have body (plaintext : Pqxdh.Bytes) :
      erasedSendObserved (source := source) keep kdf world stop direction position reserve route frameDecode
        target plaintext (observations, beforeWord) =
      (fun result => (result.1, (observations, result.2))) <$>
        erasedSendPublic (source := source) keep kdf world stop direction position reserve route frameDecode
          target plaintext beforeWord := by
    cases target <;> rfl
  rw [body left, body right, masked_erased_run_map, masked_erased_run_map]
  exact (record_public_send_payload_masked keep stamp respects decode crypto kdf world stop direction position fits
    reserve route frameDecode target left right same beforeWord next counter before).map _

/-- The actual typed send interpreter supplies the masked payload law without an exposure or source certificate. -/
theorem typed_send_payload_masked {K C : Type} (keep : Pqxdh.Bytes → K)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposedLeft exposedRight : Bool)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (target : SendTarget) (left right : Pqxdh.Bytes) (same : keep left = keep right)
    (beforeWord : ObservedViewType n source P KemSK) (next : Nat) (counter : C)
    (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    maskStampedOutcome <$>
      erasedTypedSend keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex exposedLeft
        world stop direction position target left beforeWord (next, (counter, false), before.1, receiveView keep before.2) =ᵈ
    maskStampedOutcome <$>
      erasedTypedSend keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex exposedRight
        world stop direction position target right beforeWord (next, (counter, false), before.1, receiveView keep before.2) := by
  have body (plaintext : Pqxdh.Bytes) (exposed : Bool) :
      maskStampedOutcome <$>
        erasedTypedSend keep (erasedStampedKnownReduction keep (pairKnownSeen stamp) decode crypto) cfg rootIndex exposed
          world stop direction position target plaintext beforeWord
          (next, (counter, false), before.1, receiveView keep before.2) =
      maskedErasedRun keep stamp decode crypto
        (erasedSendObserved (source := source) keep cfg.setup.source world stop direction position cfg.reserveFrame cfg.route
          (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead target plaintext beforeWord)
        next counter (before.1, receiveView keep before.2) := by
    cases target <;> rfl
  rw [body left exposedLeft, body right exposedRight]
  exact record_observed_send_payload_masked keep stamp respects decode crypto cfg.setup.source world stop direction position
    fits cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead target left right same
    beforeWord.1 beforeWord.2 next counter before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.SendTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.SendTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendQuery' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendRefusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendRefusal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_refusal_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_refusal_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendGuarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendGuarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendFinished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendFinished

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendPublic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendPublic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSendObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedTypedSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedTypedSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_observed_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_observed_send_payload_masked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_send_payload_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_send_payload_masked

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_server_payload_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_physical_beacon_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_world_send_payload_masked,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_refusal_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_guarded_send_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_finished_send_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_observed_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_public_send_payload_masked]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.typed_send_payload_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_observed_send_payload_masked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
