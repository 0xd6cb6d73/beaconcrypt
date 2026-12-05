-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWorldPrograms
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBuildCompleteSource

/-! The original post-callback native boundary masks only current uniform accounting after the complete actual body has run. Component World callbacks preserve that exact boundary and every reached provider, permanent receipt, root cache and CTX coordinate. Concrete callback source and supported-prefix facts are supplied internally for adaptive World programs; no caller body or poststate certificate is an input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private def maskWord (before : State n source P KemSK) : State n source P KemSK :=
  ((maskNative before.1.1, before.1.2), before.2)

private def maskSourceWord (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

private theorem mask_word_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (maskWord before) = maskSourceWord (projectState key cache before) := rfl

/-- The original native boundary applies its current-only mask after the actual callback and retains its complete result. -/
noncomputable def finishNative (work : ServiceM n source P KemSK A) : ServiceM n source P KemSK A := fun before =>
  (fun result => (result.1, maskWord result.2)) <$> work.run before

private theorem finish_native_run (work : ServiceM n source P KemSK A) (before : State n source P KemSK) :
    (finishNative work).run before = (fun result => (result.1, maskWord result.2)) <$> work.run before := rfl

private theorem native_finish_run
    (work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH work).run before =
      (fun result => (result.1, maskSourceWord result.2)) <$> work.run before := rfl

namespace World
/-- Actual masked World callbacks retain the literal post-callback native boundary. -/
noncomputable def maskedQueries : QueryImpl (EnvEffects n) (ServiceM n source P KemSK) :=
  fun query => finishNative (queries query)

/-- The same native boundary wraps the literal original World callbacks. -/
noncomputable def maskedNativeQueries : QueryImpl (EnvEffects n)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  fun query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH (nativeQueries query)

/-- Each actual World callback restores its complete original reached Word through exactly the original current-only mask. -/
theorem masked_query_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    Prod.map id (fun state : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      projectState key state.2.2.cache state.1) <$>
      (interpret decode ctxCrypto key crypto world stop direction ordinal maskedQueries query).run (before, ctx) =
      (nativeInterpret crypto world stop maskedNativeQueries query).run (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simp only [maskedQueries, maskedNativeQueries, finish_native_run, native_finish_run,
    queries, nativeQueries, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq, mask_word_source]
  simpa only [Functor.map_map] using congrArg
    (fun actual => (fun result => (result.1.1, maskSourceWord result.1.2)) <$> actual)
    (effects_word_source decode ctxCrypto key crypto world stop direction ordinal query before ctx held)

/-- Actual post-callback masks preserve all current and permanent historical prefix facts at the same reached CTX state. -/
theorem masked_query_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (EnvEffects n).Range query × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((interpret decode ctxCrypto key crypto world stop direction ordinal maskedQueries query).run
      (before, ctx))) :
    PrefixInv key result.2.2 result.2.1 := by
  rw [interpret_query_run] at supported
  simp only [maskedQueries, queries, finish_native_run, simulateQ_map, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact BuildPreservation.mask_word_prefix key raw.2 raw.1.2
    (effects_word_prefix decode ctxCrypto key crypto world stop direction ordinal query before ctx held raw reached)

/-- Every adaptive program over the actual masked World-effect callbacks restores its complete original Word from the internal prefix invariant. -/
theorem masked_program_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (EnvEffects n) A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ maskedQueries work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ maskedNativeQueries work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret decode ctxCrypto key crypto world stop direction ordinal maskedQueries)
      (nativeInterpret crypto world stop maskedNativeQueries)
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => masked_query_prefix decode ctxCrypto key crypto world stop direction ordinal
        query state.1 state.2 held)
      (fun query state held => masked_query_source decode ctxCrypto key crypto world stop direction ordinal
        query state.1 state.2 held)
      work (before, ctx) held)

/-- Every actual adaptive masked World-effect program derives its supported complete post-prefix internally. -/
theorem masked_program_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (EnvEffects n) A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ maskedQueries work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret decode ctxCrypto key crypto world stop direction ordinal maskedQueries)
    (fun state => PrefixInv key state.2 state.1)
    (fun query state held => masked_query_prefix decode ctxCrypto key crypto world stop direction ordinal
      query state.1 state.2 held)
    work (before, ctx) held raw reached

end World
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedNativeQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedNativeQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix,
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv']

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.masked_query_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
