-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordOpenData

/-! The ordinary Slot opening invokes the literal fixed-envelope Material.openingCall once and retains exact shared-hash/conditional native-opening bookkeeping. Malformed payload/AD makes no component call. Complete original Word/CTX and every old receipt remain separate from the later source comparison and storage/controller assembly. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening (source_opening_hash_run)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem raw_open_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem raw_open_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem raw_open_map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- One literal all-input compound opening returns the actual optional reply and updates only the original ordinary accounting metadata, with no extra hash/open query or source evaluator. -/
noncomputable def openingWorld
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    StateT (RecordState n) (OracleComp ServiceSpec) (Option Pqxdh.Bytes) := fun before => do
  let reply ← simulateQ ctxQueries (Material.openingCall input)
  pure (reply, match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
    | none => before
    | some slices => if admitted : input.context.associatedData.length = 151 then
        afterRawOpening before input slices admitted else before)

/-- The complete native Word wrapper commits the reached opening World over the original provider/history/root tuple, without a mask or new query. -/
noncomputable def openingWord
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    ServiceM n source P KemSK (Option Pqxdh.Bytes) := worldWork (openingWorld input)

/-- Exact actual-body transport retains the full changing opening World/CTX and every other Word field. -/
theorem opening_word_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((openingWord input).run before))).run ctx =
      (fun result => ((result.1.1, replaceRecord result.1.2 before), result.2)) <$>
        (simulateQ (Component.source decode crypto key)
          (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((openingWorld input).run before.1.1.server.world.world))).run ctx := by
  rw [openingWord, world_work_run]
  simp only [simulateQ_map, StateT.run_map]

/-- Actual parser/AD admission exposes the SAME one-hash reply/cache and exact known/selected histories, retaining conditional AEAD None and ordinary count metadata. -/
theorem opening_world_run (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices)
    (width : input.context.associatedData.length = 151)
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) :
    let native := RawCtxInterpretedArguments.toOpenInput
      (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)
    let canonical := AdaptiveCtxSharedModes.canonicalProjection (RawCtxSelectedMessageOpening.entry next input.material ctx)
    let target := RawCtxCanonicalOpening.selectedTarget native slices parsed width
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((openingWorld input).run before))).run (next, ctx) =
      (fun result => ((if result.1.toList = slices.commitment then
          RawCtxSourceOpen.baseOpen crypto (RawCtxSourceOpen.baseInput native slices) else none,
        afterRawOpening before input slices width),
        (Material.nextAfterOpening next input,
          RawCtxSelectedMessageOpening.retain next input.material ctx
            (RawCtxCanonicalOpening.afterOpening canonical target result.2)))) <$>
        (ctxRandomOracle (rawOpenAddress input slices width key)).run ctx.cache := by
  have opened := Component.opening_source key input crypto next ctx width slices parsed
  dsimp only [StateT.run] at opened
  simp only [openingWorld, StateT.run, simulateQ_bind, simulateQ_pure, evaluate_ctx, parsed,
    dite_eq_left width, raw_open_bind_apply, raw_open_pure_apply]
  rw [opened]
  simp only [bind_map_left]
  rw [source_opening_hash_run crypto _ _ _ _ parsed width]
  dsimp only [RawCtxInterpretedArguments.mapInput, RawCtxInterpretedArguments.toOpenInput]
  rw [raw_open_address_source key input slices width]
  simp only [bind_pure_comp, Functor.map_map]
  rcases input with ⟨material, sequence, context⟩
  cases material <;> rfl

/-- The SAME actual admitted opening support supplies its reached domain, cache extension and cached digest; no caller poststate/cache or AEAD-success premise appears. -/
theorem opening_world_cached (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices)
    (width : input.context.associatedData.length = 151)
    (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : RecordState n) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : Cache.Domain key before.primitive.2 ctx.cache)
    (result : (Option Pqxdh.Bytes × RecordState n) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((openingWorld input).run before))).run (next, ctx))) :
    result.1.2 = afterRawOpening before input slices width ∧
      Cache.Domain key result.1.2.primitive.2 result.2.2.cache ∧
      ctx.cache ≤ result.2.2.cache ∧
      ∃ digest, result.2.2.cache (rawOpenAddress input slices width key) = some digest := by
  rw [opening_world_run key input slices parsed width crypto kdf world stop direction ordinal,
    support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  have cached := MldsaSharedAuthentication.query_cached (rawOpenAddress input slices width key).2 ctx.cache raw reached
  refine ⟨rfl, ?_, ?_, raw.1, ?_⟩
  · rcases input with ⟨material, sequence, context⟩
    cases material <;> exact after_raw_open_domain key before ctx.cache _ slices width held raw reached
  · rcases input with ⟨material, sequence, context⟩
    cases material <;> exact cached.1
  · rcases input with ⟨material, sequence, context⟩
    cases material <;> exact cached.2

/-- Actual malformed payload or AD is rejected before any component query and leaves the complete Word unchanged. -/
theorem opening_word_rejected
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (rejected : RawCtxFrameDecoding.fromPayload input.context.frame.payload = none ∨
      input.context.associatedData.length ≠ 151) :
    (openingWord input : ServiceM n source P KemSK (Option Pqxdh.Bytes)) = pure none := by
  have refused := (Material.opening_rejected input rejected).1
  funext before
  change (openingWord input).run before = (pure none : ServiceM n source P KemSK (Option Pqxdh.Bytes)).run before
  rw [openingWord, world_work_run]
  simp only [openingWorld, StateT.run, refused, simulateQ_pure, pure_bind, map_pure]
  rcases rejected with malformed | width
  · simp only [malformed]
    rfl
  · cases RawCtxFrameDecoding.fromPayload input.context.frame.payload <;>
      simp only [dite_eq_right width] <;> rfl

/-- Every all-input ordinary opening derives its full combined Prefix from the SAME literal component execution. Parser refusal, digest mismatch and AEAD None require no caller certificate. -/
theorem opening_word_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option Pqxdh.Bytes × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((openingWord input).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  classical
  have untouched := simulateQ_run_preserves_inv_of_query
    (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
    Known.Untouched (Component.source_preserves _ crypto key)
    (simulateQ (evaluateCells kdf world stop direction ordinal) ((openingWord input).run before))
    ctx held.2.2.2 result supported
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none =>
      rw [opening_word_rejected input (Or.inl parsed)] at supported
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      exact held
  | some slices =>
      by_cases width : input.context.associatedData.length = 151
      · rw [opening_word_run, support_map] at supported
        obtain ⟨actual, reached, rfl⟩ := supported
        have facts := opening_world_cached key input slices parsed width crypto kdf world stop direction ordinal
          before.1.1.server.world.world ctx.1 ctx.2 held.1 actual reached
        rcases facts with ⟨same, newer, extension, _⟩
        dsimp only at ⊢
        rw [same] at newer ⊢
        refine ⟨newer, ⟨Cache.domain_present key _ _ newer, ?_⟩, ⟨?_, ?_⟩, untouched⟩
        · intro entry member
          exact Cache.present_mono key _ ctx.2.cache actual.2.2.cache (held.2.1.2 entry member) extension
        · exact after_raw_open_local key before.1.1.server.world.world input slices width
        · exact Cache.local_mono key before.1.1.server.world.world.primitive.2
            (Cache.touch before.1.1.server.world.world.primitive.2 (rawOpenAddress input slices width))
            before.1.1.server.world.recordRequests
            (Cache.below_touch key _ _) held.2.2.1.2
      · rw [opening_word_rejected input (Or.inr width)] at supported
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        cases supported
        exact held

/-- The ordinary frame callback runs the complete opening once and retains every prior attempted frame; opening itself invokes no writer or allocator. -/
noncomputable def opening
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Option Pqxdh.Bytes) := fun past before =>
  (fun result => ((result.1, past), result.2)) <$> (openingWord input).run before

/-- Exact frame-layer transport keeps the SAME full Word/CTX result and optional plaintext, without a second component call. -/
theorem opening_run (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) (((opening input).run past).run before))).run ctx =
      (fun result => (((result.1.1, past), result.1.2), result.2)) <$>
        (simulateQ (Component.source decode crypto key)
          (simulateQ (evaluateCells kdf world stop direction ordinal) ((openingWord input).run before))).run ctx := by
  simp only [opening, StateT.run, simulateQ_map, raw_open_map_apply]

/-- The complete all-input frame callback derives its reached Prefix from its SAME opening support, with no caller parser, width, nonce or body certificate. -/
theorem opening_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) (((opening input).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [opening_run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact opening_word_prefix crypto key kdf world stop direction ordinal input before ctx held actual reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_cached
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_rejected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWorld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.afterRawOpening]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWorld excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  _root_.Pqxdh.Crypto.aeadOpen,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.openingWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.opening_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.source_opening_hash_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_cached includes [
  BeaconcryptCore.Computational.MldsaSharedAuthentication.query_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.after_raw_open_domain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_rejected includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.opening_rejected]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_world_cached,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_preserves,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_word_prefix]
