-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordPrograms

/-! Ordinary record primitives keep the literal selected/known requests and complete reached Word. Material constructors retain their own hash/seal class, every raw opening keeps its original parser/AD gate, and the selected plaintext is the actual submitted list even on refusal. Both opaque chains and all bookkeeping stay in the actual callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem record_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem material_seal_known_class (kind : QueryClass) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) :
    (Material.sealingCall decode material context plaintext).IsQueryBoundP (knownPredicate kind)
      (sealingCost kind material) := by
  cases material <;> cases kind <;>
    simp only [Material.sealingCall, Known.sealCall, sealingCost, isQueryBoundP_query_iff]
  all_goals first
    | exact fun _ => Nat.zero_lt_succ 0
    | intro counted; change False at counted; contradiction

private theorem material_open_known_class (kind : QueryClass)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    (Material.openingCall input).IsQueryBoundP (knownPredicate kind) (openingCost kind) := by
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => simp [Material.openingCall, parsed]
  | some slices =>
      by_cases width : input.context.associatedData.length = 151
      · cases material : input.material <;> cases kind <;>
          simp only [Material.openingCall, parsed, width, ite_true, material, openingCost, isQueryBoundP_query_iff]
        all_goals first
          | exact fun _ => Nat.zero_lt_succ 0
          | intro counted; change False at counted; contradiction
      · simp [Material.openingCall, parsed, width]

/-- One literal selected/known material seal has its exact original resource class before source interpretation. -/
theorem material_seal_service_class (kind : QueryClass) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) :
    (simulateQ ctxQueries (Material.sealingCall decode material context plaintext)).IsQueryBoundP
      (servicePredicate kind) (sealingCost kind material) :=
  ctx_service_bound kind _ _ (material_seal_known_class kind decode material context plaintext)

/-- Every raw opening retains its original malformed-payload/AD refusal and at most one hash/raw call, with no selected seal. -/
theorem material_open_service_class (kind : QueryClass)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    (simulateQ ctxQueries (Material.openingCall input)).IsQueryBoundP (servicePredicate kind) (openingCost kind) :=
  ctx_service_bound kind _ _ (material_open_known_class kind input)

/-- Each selected seal submits exactly its actual plaintext list; known-key seals submit no target plaintext. This fact is charged before any optional reply. -/
theorem material_seal_service_fits (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) :
    (simulateQ ctxQueries (Material.sealingCall decode material context plaintext)).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ plaintext.length) := by
  cases material <;>
    simp [Material.sealingCall, Known.sealCall, ctxQueries, AllQueriesSatisfy,
      isQueryBound_query_iff, servicePlaintextCost, knownPlaintextCost,
      AdaptiveCtxPlaintextQueryBounds.SourcePlaintextCost]

/-- The complete typed record-World seal keeps its actual optional result and changed counters/cache metadata. -/
theorem record_seal_world_class (kind : QueryClass) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : RecordState n) :
    ((recordSealWorld decode material context plaintext).run before).IsQueryBoundP (servicePredicate kind)
      (sealingCost kind material) := by
  simpa only [recordSealWorld, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
    material_seal_service_class kind decode material context plaintext

/-- The actual full native Word publication preserves the same typed-seal resource count. -/
theorem record_seal_word_class (kind : QueryClass) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((recordSealWord decode material context plaintext).run before).IsQueryBoundP (servicePredicate kind)
      (sealingCost kind material) :=
  world_work_class_bound kind _ _ (record_seal_world_class kind decode material context plaintext) before

/-- The ordinary post-seal counter conversion adds no query and keeps every reached state field. -/
theorem raw_seal_word_class (kind : QueryClass) (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((Component.Records.rawSealWord decode material context plaintext).run before).IsQueryBoundP (servicePredicate kind)
      (sealingCost kind material) := by
  simpa only [Component.Records.rawSealWord, StateT.run, isQueryBoundP_map_iff] using
    record_seal_word_class kind decode material context plaintext before

/-- The SAME actual opening Word keeps conditional opening accounting, including entered None replies, without an additional query. -/
theorem record_open_word_class (kind : QueryClass)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) (before : State n source P KemSK) :
    ((Component.Records.openingWord input).run before).IsQueryBoundP (servicePredicate kind) (openingCost kind) := by
  apply world_work_class_bound
  intro record
  simpa only [Component.Records.openingWorld, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
    material_open_service_class kind input

/-- One actual directional derive retains BOTH-chain material/state and its original KDF charge, without a CTX resource query. -/
theorem record_derive_class (kind : QueryClass)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) (before : State n source P KemSK) :
    ((Component.Records.derive chain).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [Component.Records.derive, StateT.run, isQueryBoundP_map_iff] using
    cells_service_bound kind (step chain)

/-- Every actual raw writer preserves all reservation failures, attempted frames and reached platform state, while adding no CTX resource. -/
theorem record_writer_class {E : Type} (kind : QueryClass)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.writer reserve frame).run past).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [Component.Records.writer, StateT.run, isQueryBoundP_map_iff] using
    platform_class_bound kind (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before

/-- The real raw seal retains all AD refusal and entered writer branches with the same exact material class. -/
theorem record_sealing_class {E : Type} (kind : QueryClass) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.sealing decode reserve input).run past).run before).IsQueryBoundP (servicePredicate kind)
      (sealingCost kind input.material) := by
  simp only [Component.Records.sealing, StateT.run]
  split
  · rename_i admitted
    have head := raw_seal_word_class kind decode input.material
      (Component.Records.rawSealContext input.sequence input.context admitted) input.context.plaintext before
    rw [← Nat.add_zero (sealingCost kind input.material)]
    apply isQueryBoundP_bind head
    intro result _reached
    cases result.1 with
    | none => exact isQueryBoundP_pure (servicePredicate kind) _ 0
    | some record => exact record_writer_class kind reserve _ past result.2
  · exact isQueryBoundP_pure (servicePredicate kind) _ _

/-- Ordinary full-Word seal bookkeeping retains the original submitted byte bound on every optional result. -/
theorem raw_seal_word_fits (decode : RawDecoder) (material : Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((Component.Records.rawSealWord decode material context plaintext).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ plaintext.length) := by
  simpa only [Component.Records.rawSealWord, recordSealWord, worldWork, nativeWork, recordSealWorld,
    StateT.run, bind_pure_comp, AllQueriesSatisfy, isQueryBound_map_iff] using
      material_seal_service_fits decode material context plaintext

/-- Local entered raw-seal size facts compose through the actual writer; concrete public and Fresh commands supply this local list bound internally. -/
theorem record_sealing_fits {E : Type} (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (maximum : Nat) (fits : input.context.plaintext.length ≤ maximum)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.sealing decode reserve input).run past).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) := by
  simp only [Component.Records.sealing, StateT.run]
  split
  · rename_i admitted
    apply allQueriesSatisfy_bind
    · exact (raw_seal_word_fits decode input.material
        (Component.Records.rawSealContext input.sequence input.context admitted) input.context.plaintext before).mono
        (fun _ small => small.trans fits)
    · intro result
      cases result.1 with
      | none => trivial
      | some record => exact no_seals_plaintext_fits _ maximum (record_writer_class .seal reserve _ past result.2)
  · trivial

/-- The optional pending opening makes no query without material and otherwise retains the exact one-hash/one-raw allowance. -/
theorem record_receive_open_class (kind : QueryClass)
    (pending : RawCtxInterpretedOpening.Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.receiveOpen pending).run past).run before).IsQueryBoundP (servicePredicate kind) (openingCost kind) := by
  cases found : Component.Records.recordArguments pending with
  | none => simp [Component.Records.receiveOpen, found, StateT.run_pure]
  | some input =>
      simpa only [Component.Records.receiveOpen, found, StateT.run_map, Component.Records.opening,
        record_state_map_apply, StateT.run, isQueryBoundP_map_iff] using record_open_word_class kind input before

/-- Lifting the actual directional step through the frame layer preserves its zero CTX cost. -/
theorem record_frame_derive_class (kind : QueryClass)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) (before : State n source P KemSK) :
    (((Component.Records.frameDerive chain).run past).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  simpa only [Component.Records.frameDerive, StateT.run_lift, StateT.run_bind, StateT.run_pure,
    bind_pure_comp, StateT.run_map, isQueryBoundP_map_iff] using record_derive_class kind chain before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_seal_service_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_seal_service_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_open_service_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_open_service_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_seal_service_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.material_seal_service_fits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_seal_world_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_seal_world_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_seal_word_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_seal_word_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_seal_word_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_seal_word_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_open_word_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_open_word_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_derive_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_derive_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_writer_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_writer_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_sealing_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_sealing_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_seal_word_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_seal_word_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_sealing_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_sealing_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_open_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_open_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_frame_derive_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_frame_derive_class

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_sealing_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_seal_word_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_writer_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_receive_open_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_open_word_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_sealing_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.raw_seal_word_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits]
