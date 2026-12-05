-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWorldFrames

/-! Actual raw capabilities and charged effects restore the entire reached original Word as well as complete CTX state. Concrete Record source laws and supported full-prefix preservation provide the historical-cache frame internally; no caller body, poststate, source, history or cache-extension certificate is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem capability_context_unchanged
    (query : (CapabilitySpec n).Domain) (notHash : ∀ bytes, query ≠ .hash bytes)
    (before : RecordState n) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (domain : Cache.Domain key before.primitive.2 ctx.2.cache)
    (result : ((CapabilitySpec n).Range query × RecordState n) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((capability query).run before))).run ctx)) :
    result.2 = ctx := by
  have law := capability_source decode ctxCrypto key crypto world stop direction ordinal query before ctx domain
  have projected : ((result.1.1, projectRecord key result.2.2.cache result.1.2), result.2) ∈ support
      ((fun outcome => ((outcome.1.1, projectRecord key outcome.2.2.cache outcome.1.2), outcome.2)) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal) ((capability query).run before))).run ctx) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [law, support_map] at projected
  obtain ⟨native, _reached, matching⟩ := projected
  have unchanged : afterCapability query ctx native.2 = ctx := by
    cases query <;> first | rfl | exact False.elim (notHash _ rfl)
  simpa only [unchanged] using (congrArg Prod.snd matching).symm


private theorem capability_nonhash_word_source
    (query : (CapabilitySpec n).Domain) (notHash : ∀ bytes, query ≠ .hash bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((worldWork (capability query)).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH query)).run
              (projectState key ctx.2.cache before)) := by
  let work := (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((capability query).run before.1.1.server.world.world))).run ctx
  have stage := capability_source decode ctxCrypto key crypto world stop direction ordinal
    query before.1.1.server.world.world ctx held.1
  have unchanged : ∀ record, afterCapability query ctx record = ctx := by
    intro record
    cases query <;> first | rfl | exact False.elim (notHash _ rfl)
  simp only [unchanged] at stage
  have transported := congrArg (fun actual =>
    (fun result => ((result.1.1, replaceSourceRecord result.1.2 (projectState key ctx.2.cache before)), result.2)) <$> actual) stage
  rw [world_work_run, source_world_work_run]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map] at transported ⊢
  calc
    _ = (fun result => ((result.1.1,
        replaceSourceRecord (projectRecord key result.2.2.cache result.1.2)
          (projectState key ctx.2.cache before)), result.2)) <$> work := by
      rw [← bind_pure_comp, ← bind_pure_comp]
      apply bind_congr_of_forall_mem_support
      intro raw supported
      have same := capability_context_unchanged decode ctxCrypto key crypto world stop direction ordinal
        query notHash before.1.1.server.world.world ctx held.1 raw supported
      have actual : ((raw.1.1, replaceRecord raw.1.2 before), raw.2) ∈ support
          ((simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((worldWork (capability query)).run before))).run ctx) := by
        rw [world_work_run]
        simp only [simulateQ_map, StateT.run_map, support_map]
        exact ⟨raw, supported, rfl⟩
      have post := capability_word_prefix decode ctxCrypto key crypto world stop direction ordinal
        query before ctx held _ actual
      have extension : ctx.2.cache ≤ raw.2.2.cache := by rw [same]
      have frame := replace_record_source key ctx.2.cache raw.2.2.cache raw.1.2 before
        held.1 post.1 held.2.1 extension held.2.2.1.2
      exact congrArg (fun state => pure ((raw.1.1, state), raw.2)) frame
    _ = _ := transported

/-- Every actual raw capability restores the complete original Word and full CTX state, deriving historical-cache and marker frames from its actual support internally. -/
theorem capability_word_source
    (query : (CapabilitySpec n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((worldWork (capability query)).run before))).run ctx =
      (fun result => (result, afterCapability query ctx result.2.1.1.server.world.world)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH query)).run
              (projectState key ctx.2.cache before)) := by
  by_cases hashed : ∃ bytes, query = .hash bytes
  · obtain ⟨bytes, rfl⟩ := hashed
    exact hash_word_source decode ctxCrypto key crypto world stop direction ordinal bytes before ctx
      held.1 held.2.1 held.2.2.1.2
  · have notHash : ∀ bytes, query ≠ .hash bytes := fun bytes equality => hashed ⟨bytes, equality⟩
    have unchanged : ∀ record, afterCapability query ctx record = ctx := by
      intro record
      cases query <;> first | rfl | exact False.elim (notHash _ rfl)
    simpa only [unchanged] using capability_nonhash_word_source decode ctxCrypto key crypto world stop direction ordinal
      query notHash before ctx held


private theorem effect_word_run (query : (EnvEffects n).Domain) (before : State n source P KemSK) :
    (worldWork (effects query)).run before =
      let charged := replaceRecord (chargeKind (effectKind query) before.1.1.server.world.world) before
      match query with
      | .inl coin => (worldWork (sampled (unifSpec.query coin : ProbComp _))).run charged
      | .inr request => (worldWork (capability request)).run charged := by
  cases query <;> dsimp only <;> rw [world_work_run, world_work_run] <;> rfl

private theorem source_effect_word_run (query : (EnvEffects n).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH query)).run before =
      let charged := replaceSourceRecord
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH (effectKind query)
          before.1.1.server.world.world) before
      match query with
      | .inl coin => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sampledH (unifSpec.query coin : ProbComp _))).run charged
      | .inr request => (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.capabilityH request)).run charged := by
  cases query <;> dsimp only <;> rw [source_world_work_run, source_world_work_run] <;> rfl

private theorem charge_word_source (kind : EffectKind) (cache : CtxRO.QueryCache)
    (before : State n source P KemSK) :
    projectState key cache (replaceRecord (chargeKind kind before.1.1.server.world.world) before) =
      replaceSourceRecord (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chargeKindH kind
        (projectState key cache before).1.1.server.world.world) (projectState key cache before) := rfl

/-- The actual once-charged World effect restores the entire reached original Word and full CTX result with every source/cache/history frame derived internally. -/
theorem effects_word_source
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((worldWork (effects query)).run before))).run ctx =
      (fun result => (result, afterEffect query ctx result.2.1.1.server.world.world)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH query)).run
              (projectState key ctx.2.cache before)) := by
  rw [effect_word_run, source_effect_word_run]
  cases query with
  | inl coin =>
      simpa only [afterEffect, ← charge_word_source, sampledWord, EnvEffects, OracleSpec.Range,
        OracleSpec.add_apply_inl] using
        (sampled_word_source decode ctxCrypto key crypto world stop direction ordinal
          (unifSpec.query coin : ProbComp _)
          (replaceRecord (chargeKind (effectKind (n := n) (.inl coin)) before.1.1.server.world.world) before) ctx)
  | inr request =>
      simpa only [afterEffect, ← charge_word_source, EnvEffects, OracleSpec.Range,
        OracleSpec.add_apply_inr] using
        (capability_word_source decode ctxCrypto key crypto world stop direction ordinal request
          (replaceRecord (chargeKind (effectKind (n := n) (.inr request)) before.1.1.server.world.world) before) ctx
          (charge_state_prefix (effectKind (n := n) (.inr request)) key before ctx held))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.capability_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source]
