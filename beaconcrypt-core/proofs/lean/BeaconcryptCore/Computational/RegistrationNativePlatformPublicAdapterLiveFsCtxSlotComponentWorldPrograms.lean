-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWorldSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentSigning

/-! Every adaptive program over the actual World-effect callbacks supplies its own concrete query source and supported-prefix laws. The existing conditional projection API restores the complete original Word marginal from the actual reached CTX cache; a separate support theorem retains the entire combined state. No caller syntax, body, source, poststate or selected freshness certificate is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual compiled World callbacks retain the original charged capability and coin interface. -/
noncomputable def queries : QueryImpl (EnvEffects n) (ServiceM n source P KemSK) :=
  fun query => worldWork (effects query)

/-- Literal native callbacks retain the same original World operations and complete Word state. -/
noncomputable def nativeQueries : QueryImpl (EnvEffects n)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  fun query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH query)

/-- Each actual World-effect query restores its full original Word from the reached CTX cache under the local initialized prefix. -/
theorem query_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    Prod.map id (fun state : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      projectState key state.2.2.cache state.1) <$>
      (interpret decode ctxCrypto key crypto world stop direction ordinal queries query).run
        (before, ctx) =
      (nativeInterpret crypto world stop nativeQueries query).run
        (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simp only [Functor.map_map, Prod.map_def, id_eq]
  simpa [queries, nativeQueries, Functor.map_map] using
    congrArg (fun actual => Prod.fst <$> actual)
      (effects_word_source decode ctxCrypto key crypto world stop direction ordinal query before ctx held)

/-- Every actual World-effect query preserves the complete local prefix at its genuine reached combined state. -/
theorem query_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (EnvEffects n).Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (EnvEffects n).Range query × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support
      ((interpret decode ctxCrypto key crypto world stop direction ordinal queries query).run
        (before, ctx))) :
    PrefixInv key result.2.2 result.2.1 := by
  rw [interpret_query_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact effects_word_prefix decode ctxCrypto key crypto world stop direction ordinal query before ctx held raw reached

/-- Every adaptive program over the actual World-effect callbacks restores its complete original Word from the internal prefix invariant. -/
theorem program_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (EnvEffects n) A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ queries work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ nativeQueries work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret decode ctxCrypto key crypto world stop direction ordinal queries)
      (nativeInterpret crypto world stop nativeQueries)
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => query_prefix decode ctxCrypto key crypto world stop direction ordinal
        query state.1 state.2 held)
      (fun query state held => query_source decode ctxCrypto key crypto world stop direction ordinal
        query state.1 state.2 held)
      work (before, ctx) held)

/-- Every actual adaptive World-effect program derives its supported complete post-prefix internally. -/
theorem program_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (EnvEffects n) A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ queries work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret decode ctxCrypto key crypto world stop direction ordinal queries)
    (fun state => PrefixInv key state.2 state.1)
    (fun query state held => query_prefix decode ctxCrypto key crypto world stop direction ordinal
      query state.1 state.2 held)
    work (before, ctx) held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.nativeQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.nativeQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.effects_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_prefix,
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv']

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.query_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
