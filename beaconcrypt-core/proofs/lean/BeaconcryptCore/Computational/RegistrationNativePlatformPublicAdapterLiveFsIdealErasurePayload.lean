-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureKnown

/-! The literal compound payload opening uses its original parser and width guards, selected nonce encoding or known source request. Its exact dependent reply and complete reached allocation/replay state commute jointly; known-key replies remain raw while the selected plaintext is kept. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (encode decoder)

/-- The selected channel carries a kept reply, while the actual known channel retains its complete original bytes. -/
def PayloadReply (Kept : Type) : Slot → Type
  | .hidden _ => Option Kept
  | .known _ => Option Pqxdh.Bytes

/-- Reply erasure follows the actual material constructor and does not erase known-key plaintext. -/
def payloadReplyView {Kept : Type} (keep : Pqxdh.Bytes → Kept) (material : Slot) :
    Option Pqxdh.Bytes → PayloadReply Kept material :=
  match material with
  | .hidden _ => Option.map keep
  | .known _ => id

/-- Literal original parser, width and encoding select precisely one erased selected or unchanged known call. -/
noncomputable def erasedMaterialOpening {Kept : Type}
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    OracleComp (ErasedKnownSpec Kept) (PayloadReply Kept input.material) :=
  match input.material with
  | .hidden nonce =>
    match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
    | none => pure none
    | some _ => if input.context.associatedData.length = 151 then
        (ErasedKnownSpec Kept).query (.inl (.inr (encode nonce input.sequence input.context)))
      else pure none
  | .known material =>
    match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
    | none => pure none
    | some _ => if input.context.associatedData.length = 151 then
        let native : RawCtxWholeOwner.OpenInput := ⟨material, input.sequence, input.context⟩
        (ErasedKnownSpec Kept).query (.inr ⟨RawCtxSourceOpen.sourceKey native, decoder,
          .inr (encode (RawCtxSourceOpen.sourceNonce native) input.sequence input.context)⟩)
      else pure none

/-- The actual compound opening jointly retains its exact reply, allocation and full reached random-replay state, including malformed and wrong-width branches. -/
theorem material_opening_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (payloadReplyView keep input.material) (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto) (Material.openingCall input)).run (next, before) =
    (simulateQ (erasedKnownReduction keep decode crypto) (erasedMaterialOpening input)).run
      (next, (before.1, receiveView keep before.2)) := by
  rcases input with ⟨materialValue, sequence, context⟩
  cases parsed : RawCtxFrameDecoding.fromPayload context.frame.payload with
  | none =>
    cases material : materialValue <;>
      simp [Material.openingCall, erasedMaterialOpening, parsed, payloadReplyView, simulateQ_pure, StateT.run_pure, PayloadReply, ErasedKnownSpec] <;> rfl
  | some slices =>
    by_cases width : context.associatedData.length = 151
    · cases material : materialValue with
      | hidden nonce =>
        have law := random_known_query_view keep fits decode crypto
          (.inl (.inr (encode nonce sequence context))) next before
        simpa [Material.openingCall, erasedMaterialOpening, parsed, width, material,
          payloadReplyView, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
          PayloadReply, ErasedKnownSpec, simulateQ_spec_query] using law
      | known value =>
        let native : RawCtxWholeOwner.OpenInput := ⟨value, sequence, context⟩
        have law := random_known_query_view keep fits decode crypto
          (.inr ⟨RawCtxSourceOpen.sourceKey native, decoder,
            .inr (encode (RawCtxSourceOpen.sourceNonce native) sequence context)⟩) next before
        simpa [Material.openingCall, erasedMaterialOpening, parsed, width, material, native,
          payloadReplyView, eraseKnownQuery, eraseKnownReply, PayloadReply, ErasedKnownSpec, simulateQ_spec_query] using law
    · cases material : materialValue <;>
        simp [Material.openingCall, erasedMaterialOpening, parsed, width, payloadReplyView, simulateQ_pure, StateT.run_pure, PayloadReply, ErasedKnownSpec] <;> rfl

/-- The identical literal opening preserves the approved class stamp and BOTH counters in the same full supported computation. -/
theorem material_opening_stamped_view {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    {direction : Direction} {position : Nat} (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (next : Nat) (before : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (payloadReplyView keep input.material) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto) (Material.openingCall input)).run (next, before) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto) (erasedMaterialOpening input)).run
      (next, (before.1, before.2.1, receiveView keep before.2.2)) := by
  rcases input with ⟨materialValue, sequence, context⟩
  cases parsed : RawCtxFrameDecoding.fromPayload context.frame.payload with
  | none =>
    cases material : materialValue <;>
      simp [Material.openingCall, erasedMaterialOpening, parsed, payloadReplyView, simulateQ_pure, StateT.run_pure, PayloadReply, ErasedKnownSpec] <;> rfl
  | some slices =>
    by_cases width : context.associatedData.length = 151
    · cases material : materialValue with
      | hidden nonce =>
        have law := random_stamped_known_query_view keep fits stamp respects decode crypto
          (.inl (.inr (encode nonce sequence context))) next before
        simpa [Material.openingCall, erasedMaterialOpening, parsed, width, material,
          payloadReplyView, eraseKnownQuery, eraseKnownReply, eraseQuery, eraseReply,
          PayloadReply, ErasedKnownSpec, simulateQ_spec_query] using law
      | known value =>
        let native : RawCtxWholeOwner.OpenInput := ⟨value, sequence, context⟩
        have law := random_stamped_known_query_view keep fits stamp respects decode crypto
          (.inr ⟨RawCtxSourceOpen.sourceKey native, decoder,
            .inr (encode (RawCtxSourceOpen.sourceNonce native) sequence context)⟩) next before
        simpa [Material.openingCall, erasedMaterialOpening, parsed, width, material, native,
          payloadReplyView, eraseKnownQuery, eraseKnownReply, PayloadReply, ErasedKnownSpec, simulateQ_spec_query] using law
    · cases material : materialValue <;>
        simp [Material.openingCall, erasedMaterialOpening, parsed, width, payloadReplyView, simulateQ_pure, StateT.run_pure, PayloadReply, ErasedKnownSpec] <;> rfl

/-- Commit exactly the actual opening hash/count/cache update over the retained current state; all physical owner fields stay unchanged. -/
def payloadViewedState {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let current := before.1.1.1.world.world
  let after := match RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) with
    | none => current
    | some _ => InitialOpening.afterPayloadHash material prepared context current
  ((replaceViewedPrimitive (source := source) after.primitive before.1.1, before.1.2), before.2)

/-- The actual hash commit and current owner classification commute without a physical-frame promise. -/
theorem payload_hash_commit_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (direction : Direction) (position : Nat) (material : Slot) (prepared : U64)
    (payload : Slice U8) (context : record.OpenFrameContext) (before : State n source P KemSK) :
    slotView direction position (replaceRecord
      (match RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) with
      | none => before.1.1.server.world.world
      | some _ => InitialOpening.afterPayloadHash material prepared context before.1.1.server.world.world) before) =
      payloadViewedState (source := source) material prepared payload context (slotView direction position before) := by
  cases parsed : RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) <;>
    simp only [payloadViewedState, parsed] <;> rfl

/-- Literal cell interpretation of this actual payload Word is one original opening call and its exact full reached-state commit. -/
theorem payload_word_cells_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) :
    simulateQ (evaluateCells kdf world stop direction position)
        ((InitialOpening.payloadWord material prepared payload context).run before) =
      (fun reply => (reply, replaceRecord
        (match RawCtxFrameDecoding.fromPayload (TranscriptAuthParts.absSlice payload) with
        | none => before.1.1.server.world.world
        | some _ => InitialOpening.afterPayloadHash material prepared context before.1.1.server.world.world) before)) <$>
        Material.openingCall (InitialOpening.payloadInput material prepared payload context) := by
  rw [InitialOpening.payloadWord, world_work_run]
  simp only [InitialOpening.payloadWorld, StateT.run, simulateQ_map,
    bind_pure_comp, Functor.map_map]
  rw [evaluate_ctx]
  rfl

/-- The canonical actual payload Word runs the erased opening once and commits the same original hash metadata over its entering view. -/
noncomputable def erasedPayloadWord {Kept : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext) :
    StateT (SlotViewType n source P KemSK) (OracleComp (ErasedKnownSpec Kept)) (PayloadReply Kept material) := fun before =>
  (fun reply => (reply, payloadViewedState (source := source) material prepared payload context before)) <$>
    erasedMaterialOpening (InitialOpening.payloadInput material prepared payload context)

/-- The actual original payload Word commutes jointly with the full entering/reached view and compiled random-replay state, retaining every cache update and bill. -/
theorem payload_word_compiled_view {Kept : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keep : Pqxdh.Bytes → Kept) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (next : Nat) (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    Prod.map (Prod.map (payloadReplyView keep material) (slotView direction position))
        (Prod.map id (Prod.map id (receiveView keep))) <$>
      (simulateQ (randomKnownReduction decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((InitialOpening.payloadWord material prepared payload context).run before))).run (next, replay) =
    (simulateQ (erasedKnownReduction keep decode crypto)
      ((erasedPayloadWord (source := source) material prepared payload context).run (slotView direction position before))).run
        (next, (replay.1, receiveView keep replay.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have law := material_opening_view keep fits decode crypto
    (InitialOpening.payloadInput material prepared payload context) next replay
  have mapped := congrArg (Functor.map (fun result =>
    ((result.1, payloadViewedState (source := source) material prepared payload context (slotView direction position before)), result.2))) law
  rw [payload_word_cells_run (source := source)]
  simpa only [erasedPayloadWord, StateT.run, simulateQ_map, StateT.run_map, map_apply, Functor.map_map,
    Function.comp_def, Prod.map, Prod.map_apply, InitialOpening.payloadInput, payload_hash_commit_view (source := source)] using mapped

/-- The SAME actual payload Word also retains the approved class stamp and BOTH counters with its exact full reached-state update. -/
theorem payload_word_compiled_stamped_view {Kept C : Type} {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (keep : Pqxdh.Bytes → Kept) (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) (next : Nat) (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    Prod.map (Prod.map (payloadReplyView keep material) (slotView direction position))
        (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
      (simulateQ (stampedKnownReduction stamp decode crypto)
        (simulateQ (evaluateCells kdf world stop direction position)
          ((InitialOpening.payloadWord material prepared payload context).run before))).run (next, replay) =
    (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
      ((erasedPayloadWord (source := source) material prepared payload context).run (slotView direction position before))).run
        (next, (replay.1, replay.2.1, receiveView keep replay.2.2)) := by
  have map_apply {A B S : Type} (post : A → B) (work : StateT S ProbComp A) (state : S) :
      (post <$> work) state = (fun result => (post result.1, result.2)) <$> work state :=
    StateT.run_map post work state
  have law := material_opening_stamped_view keep fits stamp respects decode crypto
    (InitialOpening.payloadInput material prepared payload context) next replay
  have mapped := congrArg (Functor.map (fun result =>
    ((result.1, payloadViewedState (source := source) material prepared payload context (slotView direction position before)), result.2))) law
  rw [payload_word_cells_run (source := source)]
  simpa only [erasedPayloadWord, StateT.run, simulateQ_map, StateT.run_map, map_apply, Functor.map_map,
    Function.comp_def, Prod.map, Prod.map_apply, InitialOpening.payloadInput, payload_hash_commit_view (source := source)] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PayloadReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.PayloadReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadReplyView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadReplyView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedMaterialOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedMaterialOpening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_stamped_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadViewedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payloadViewedState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_hash_commit_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_hash_commit_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_cells_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_cells_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPayloadWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedPayloadWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_stamped_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_stamped_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_known_query_view]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.random_stamped_known_query_view]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_view]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_word_compiled_stamped_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_opening_stamped_view]
