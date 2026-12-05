-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentTypedWord

/-! Adaptive typed work and the original fixed raw low compiler retain the same actual command sequence, observations and full reached Word. All per-query source/prefix laws are supplied internally by the concrete command dispatcher; final CTX is retained for support preservation and erased only in the explicitly native source marginal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
variable (rootIndex : Nat) (exposed : Bool)

private noncomputable def interpreted : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT ((List (Option CellService.Handle) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  ((Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
    (CellService.keyAt cfg.setup.source world (direction, ordinal))).mapStateTBase
      ((evaluateCells cfg.setup.source world stop direction ordinal).mapStateTBase
        (typedQueries cfg rootIndex exposed))).flattenStateT

private noncomputable def nativeInterpreted : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (List (Option CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ProbComp) :=
  (CellService.impl cfg.setup.source world stop + CellService.coins).mapStateTBase
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH cfg rootIndex exposed)

private theorem query_run (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (interpreted cfg world stop direction ordinal rootIndex exposed query).run (before, ctx) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
          (CellService.keyAt cfg.setup.source world (direction, ordinal)))
          (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
            ((typedQueries cfg rootIndex exposed query).run before))).run ctx := rfl

private theorem program_run (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
      (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (typedQueries cfg rootIndex exposed) work).run before))).run ctx =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (interpreted cfg world stop direction ordinal rootIndex exposed) work).run (before, ctx) := by
  simpa only [interpreted, QueryImpl.simulateQ_mapStateTBase_run] using
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      ((evaluateCells cfg.setup.source world stop direction ordinal).mapStateTBase
        (typedQueries cfg rootIndex exposed)) work before ctx)

private theorem native_program_run (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (simulateQ (nativeInterpreted cfg world stop rootIndex exposed) work).run before =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH cfg rootIndex exposed) work).run before) :=
  (QueryImpl.simulateQ_mapStateTBase_run (CellService.impl cfg.setup.source world stop + CellService.coins)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH cfg rootIndex exposed) work before).symm

private theorem query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before.2) :
    Prod.map id (fun state => (state.1.1,
      projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2.2.cache state.1.2)) <$>
      (interpreted cfg world stop direction ordinal rootIndex exposed query).run (before, ctx) =
      (nativeInterpreted cfg world stop rootIndex exposed query).run
        (before.1, projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx.2.cache before.2) := by
  rw [query_run]
  simp only [nativeInterpreted, QueryImpl.mapStateTBase, StateT.run_mk, Functor.map_map, Prod.map_def, id_eq]
  exact typed_query_source cfg converted length world stop direction ordinal rootIndex exposed query before ctx held

private theorem query_prefix (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query ×
      ((List (Option CellService.Handle) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((interpreted cfg world stop direction ordinal rootIndex exposed query).run (before, ctx))) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2.2 result.2.1.2 := by
  rw [query_run] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact typed_query_prefix cfg world stop direction ordinal rootIndex exposed query before ctx held actual reached

/-- Every adaptive typed command program restores its original full native reply/observations/Word marginal using internally supplied concrete per-query source and same-supported preservation laws. -/
theorem typed_program_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before.2) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
        (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
          ((simulateQ (typedQueries cfg rootIndex exposed) work).run before))).run ctx =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH cfg rootIndex exposed) work).run
          (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  rw [program_run, ← native_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpreted cfg world stop direction ordinal rootIndex exposed)
      (nativeInterpreted cfg world stop rootIndex exposed)
      (fun state => PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2 state.1.2)
      (fun state => (state.1.1,
        projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2.2.cache state.1.2))
      (fun query state held => query_prefix cfg world stop direction ordinal rootIndex exposed query state.1 state.2 held)
      (fun query state held => query_source cfg world stop direction ordinal rootIndex exposed converted length query state.1 state.2 held)
      work (before, ctx) held)

/-- Every actual adaptive typed program derives its complete changing Word/CTX prefix from the same concrete supported steps and the incoming local prefix. -/
theorem typed_program_prefix
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before.2)
    (result : (A × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (typedQueries cfg rootIndex exposed) work).run before))).run ctx)) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2.2 := by
  rw [program_run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpreted cfg world stop direction ordinal rootIndex exposed)
    (fun state => PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2 state.1.2)
    (fun query state held => query_prefix cfg world stop direction ordinal rootIndex exposed query state.1 state.2 held)
    work (before, ctx) held actual reached

/-- The original low compiler keeps its fixed raw parser, pre-tick exposure ordinal and per-call observation reset, executing the same concrete component typed AST once. -/
noncomputable def lowQueries (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    ServiceM n source P KemSK (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      List (Option CellService.Handle)) := fun before =>
  (fun result => ((result.1, result.2.1), result.2.2)) <$>
    (simulateQ (typedQueries cfg rootIndex
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))).run ([], before)

private theorem low_run (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State n source P KemSK) :
    (lowQueries cfg rootIndex parsed query).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (typedQueries cfg rootIndex
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
          (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))).run ([], before) := rfl

private theorem native_low_run (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lowH cfg rootIndex parsed query).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.typedH cfg rootIndex
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
          (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))).run ([], before) := rfl

/-- Actual fixed raw low execution restores the entire original reply/observations/Word marginal from concrete typed laws, without a caller parser, callback, body or poststate certificate. -/
theorem low_query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
        (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
          ((lowQueries cfg rootIndex parsed query).run before))).run ctx =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lowH cfg rootIndex parsed query).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  have law := typed_program_source cfg world stop direction ordinal rootIndex
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
      (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query))))
    converted length
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)) ([], before) ctx held
  have mapped := congrArg (fun actual => (fun result => ((result.1, result.2.1), result.2.2)) <$> actual) law
  simpa only [low_run, native_low_run, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

/-- Every supported actual raw low call derives full changing Word/CTX prefix from its own fixed parser/typed AST and internally supplied concrete callbacks. -/
theorem low_query_prefix
    (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (result : ((RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × List (Option CellService.Handle)) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((lowQueries cfg rootIndex parsed query).run before))).run ctx)) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2 := by
  rw [low_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  obtain ⟨actual, reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact typed_program_prefix cfg world stop direction ordinal rootIndex
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
      (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query))))
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)) ([], before) ctx held actual reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_query_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typedQueries,
  BeaconcryptCore.Computational.RegistrationNativeRawAdapter.adapter,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed,
  BeaconcryptCore.Computational.RegistrationNativeConcreteCodec.wire]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.typed_program_prefix]
