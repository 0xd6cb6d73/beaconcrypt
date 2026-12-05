-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePayload

/-! Material-dependent ABI conversion keeps known replies raw, preserves the selected representability gate, and applies the actual runtime mask to the same reached state. Both compiled random and class-stamped payload runs commute jointly. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)

/-- The selected ABI reply carries only the kept value; the actual known reply retains its complete original Slice. -/
def PayloadAbiReply (Kept : Type) : Slot → Type
  | .hidden _ => Option Kept
  | .known _ => core.option.Option (Slice U8)

/-- Material-dependent ABI projection never erases a known-key reply. -/
def payloadAbiReplyView {Kept : Type} (keep : Pqxdh.Bytes → Kept) (material : Slot) :
    core.option.Option (Slice U8) → PayloadAbiReply Kept material :=
  match material with
  | .hidden _ => keptPayloadReply keep
  | .known _ => id

/-- The literal original optional Slice conversion factors through only the selected kept reply and its actual length gate. -/
noncomputable def erasedPayloadAbiReply {Kept : Type} (keep : Pqxdh.Bytes → Kept) (material : Slot) :
    PayloadReply Kept material → PayloadAbiReply Kept material :=
  match material with
  | .hidden _ => erasedOpenedReply keep
  | .known _ => RegistrationAuthenticationShared.openedBytes

/-- The same actual ABI result is retained in every material and optional-result branch. -/
theorem payload_abi_reply_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (material : Slot) (reply : Option Pqxdh.Bytes) :
    payloadAbiReplyView keep material (RegistrationAuthenticationShared.openedBytes reply) =
      erasedPayloadAbiReply keep material (payloadReplyView keep material reply) := by
  cases material with
  | hidden nonce => exact opened_bytes_kept keep fits reply
  | known value => rfl

/-- The original callback's ABI map and real postmask act on one complete reached Word result. -/
theorem payload_masked_material_run {Kept : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keep : Pqxdh.Bytes → Kept) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) :
    Prod.map (payloadAbiReplyView keep material) (slotView direction position) <$>
        ((InitialOpening.payloadMaskedWord material prepared payload context).run before) =
      Prod.map (erasedPayloadAbiReply keep material) (maskViewedSlot (source := source)) <$>
        (Prod.map (payloadReplyView keep material) (slotView direction position) <$>
          ((InitialOpening.payloadWord material prepared payload context).run before)) := by
  rw [InitialOpening.payloadMaskedWord, finish_native_run]
  simp only [InitialOpening.payloadAbiWord, StateT.run_map, Functor.map_map]
  apply congrArg (fun post => post <$> (InitialOpening.payloadWord material prepared payload context).run before)
  funext result
  simp only [Prod.map, payload_abi_reply_view keep fits material result.1,
    slotView_mask_current]

/-- Canonical material-dependent ABI conversion and the real postmask retain the same erased opening and full reached view. -/
noncomputable def erasedPayloadMaskedWord {Kept : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keep : Pqxdh.Bytes → Kept) (material : Slot) (prepared : U64) (payload : Slice U8)
    (context : record.OpenFrameContext) :
    StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)) (PayloadAbiReply Kept material) := fun before =>
  Prod.map (erasedPayloadAbiReply keep material) (maskViewedSlot (source := source)) <$>
    (erasedPayloadWord (source := source) material prepared payload context).run before

/-- The actual ABI-plus-mask callback commutes with compiled random replay, keeping known bytes raw and applying the mask only to the same reached view. -/
theorem payload_masked_compiled_view {Kept : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keep : Pqxdh.Bytes → Kept) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map (payloadAbiReplyView keep material) (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((InitialOpening.payloadMaskedWord material prepared payload context).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      ((erasedPayloadMaskedWord (source := source) keep material prepared payload context).run (slotView direction position before))).run
        (next, (replay.1, receiveView keep replay.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have map_eta {A B E F : Type} (left : A → E) (right : B → F) :
      Prod.map left right = (fun result => (left result.1, right result.2)) := by
    funext result
    cases result
    rfl
  have initialRaw := congrArg (fun work => (simulateQ (randomKnownReduction decode crypto)
    (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, replay))
    (payload_masked_material_run keep direction position fits material prepared payload context before)
  have initial := congrArg (Functor.map (Prod.map id (Prod.map id (Prod.map id (receiveView keep))))) initialRaw
  have law := payload_word_compiled_view keep direction position fits decode crypto kdf world stop
    material prepared payload context before next replay
  have mapped := congrArg (Functor.map (Prod.map
    (Prod.map (erasedPayloadAbiReply keep material) (maskViewedSlot (source := source))) id)) law
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at initial mapped
  simpa only [erasedPayloadMaskedWord, StateT.run, simulateQ_map, StateT.run_map, map_apply,
    Functor.map_map, Function.comp_def, map_eta, id_eq] using initial.trans mapped

/-- The identical ABI-plus-mask callback preserves the approved class stamp and BOTH actual counters jointly. -/
theorem payload_masked_compiled_stamped_view {Kept C : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keep : Pqxdh.Bytes → Kept) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map (payloadAbiReplyView keep material) (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((InitialOpening.payloadMaskedWord material prepared payload context).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      ((erasedPayloadMaskedWord (source := source) keep material prepared payload context).run (slotView direction position before))).run
        (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have map_eta {A B E F : Type} (left : A → E) (right : B → F) :
      Prod.map left right = (fun result => (left result.1, right result.2)) := by
    funext result
    cases result
    rfl
  have initialRaw := congrArg (fun work => (simulateQ (stampedKnownReduction stamp decode crypto)
    (simulateQ (evaluateCells kdf world stop direction position) work)).run (next, replay))
    (payload_masked_material_run keep direction position fits material prepared payload context before)
  have initial := congrArg (Functor.map (Prod.map id (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))))) initialRaw
  have law := payload_word_compiled_stamped_view keep direction position fits stamp respects decode crypto kdf world stop
    material prepared payload context before next replay
  have mapped := congrArg (Functor.map (Prod.map
    (Prod.map (erasedPayloadAbiReply keep material) (maskViewedSlot (source := source))) id)) law
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] at initial mapped
  simpa only [erasedPayloadMaskedWord, StateT.run, simulateQ_map, StateT.run_map, map_apply,
    Functor.map_map, Function.comp_def, map_eta, id_eq] using initial.trans mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PayloadAbiReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PayloadAbiReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadAbiReplyView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadAbiReplyView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPayloadAbiReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPayloadAbiReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_abi_reply_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_abi_reply_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_material_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_material_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPayloadMaskedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPayloadMaskedWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_stamped_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_abi_reply_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.opened_bytes_kept]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_material_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_compiled_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_stamped_view]
