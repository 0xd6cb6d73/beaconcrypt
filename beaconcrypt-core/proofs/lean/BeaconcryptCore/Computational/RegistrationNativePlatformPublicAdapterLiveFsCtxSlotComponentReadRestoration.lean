-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentWordDispatch

/-! A source-only comparison restores original read replies on the already interpreted full Word/CTX carrier. Non-read callbacks stay exactly the actual component computation. The executable wordQueries and its CTX AST are unchanged; this comparison is used only to relate the specified key-retaining event across the withheld-read boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The actual component interpretation retains the full reached Word and CTX. The selected key occurs only in this source interpreter, never in the executable Word AST. -/
noncomputable def interpretedWord : QueryImpl (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
    (StateT (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  interpret RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
    (CellService.keyAt cfg.setup.source world (direction, ordinal)) cfg.setup.source world stop direction ordinal
    (wordQueries cfg rootIndex target)

private def nativeReadMask (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)

omit primitive in
private theorem read_mask_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (afterRead before) = nativeReadMask (projectState key cache before) := rfl

private theorem native_read_fixed (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (fun result => (result.1, nativeReadMask before)) <$>
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH cfg.created cfg.credential target transcript request).run before) =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH cfg.created cfg.credential target transcript request).run before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH, StateT.run,
    bind_pure_comp, simulateQ_map, Functor.map_map, nativeReadMask]

/-- This source-only comparator uses the original read reply and the proved same masked symbolic lower state. Every other query is the unchanged actual interpreted component operation; it is not an executable compiler or an additional runtime query. -/
noncomputable def sourceWord : QueryImpl (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
    (StateT (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp)
  | .read transcript request => fun state =>
      (fun result => (result.1, (afterRead state.1, state.2))) <$>
        simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH cfg.created cfg.credential target transcript request).run
            (projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2.2.cache state.1))
  | .view => interpretedWord cfg rootIndex target world stop direction ordinal .view
  | .low parsed query => interpretedWord cfg rootIndex target world stop direction ordinal (.low parsed query)
  | .kem handle => interpretedWord cfg rootIndex target world stop direction ordinal (.kem handle)

/-- The source-only restored read has the complete original native reply/Word projection, with its actual lower state supplied internally and no unwithheld or source/body/poststate certificate. -/
theorem source_read_projection (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    Prod.map id (fun state => projectState key state.2.2.cache state.1) <$>
      (sourceWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run (before, ctx) =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target (.read transcript request)).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  simp only [sourceWord, StateT.run, Functor.map_map, Prod.map_def, id_eq, read_mask_source,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH]
  exact native_read_fixed cfg target world stop transcript request _

/-- The source-only restored comparator preserves all changing Word/CTX prefix facts from the SAME actual support. Read replies retain the unchanged CTX and original current-only mask; non-read cases use the closed actual Word callbacks. -/
theorem source_word_prefix
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (result : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
      (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((sourceWord cfg rootIndex target world stop direction ordinal query).run (before, ctx))) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2.2 result.2.1 := by
  cases query with
  | read transcript request =>
    simp only [sourceWord, StateT.run] at supported
    obtain ⟨actual, _reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact BuildPreservation.mask_word_prefix _ ctx before held
  | view =>
    rw [sourceWord, interpretedWord, interpret_query_run, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact word_query_prefix cfg rootIndex target world stop direction ordinal .view before ctx held actual reached
  | low parsed query =>
    rw [sourceWord, interpretedWord, interpret_query_run, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact word_query_prefix cfg rootIndex target world stop direction ordinal (.low parsed query) before ctx held actual reached
  | kem handle =>
    rw [sourceWord, interpretedWord, interpret_query_run, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact word_query_prefix cfg rootIndex target world stop direction ordinal (.kem handle) before ctx held actual reached

/-- Every query of the source-only restored comparison projects to the actual original native Word, including selected material reads. All backend source facts are derived internally; only original conversion/length contracts and the incoming local prefix remain. -/
theorem source_word_projection
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    Prod.map id (fun state => projectState key state.2.2.cache state.1) <$>
      (sourceWord cfg rootIndex target world stop direction ordinal query).run (before, ctx) =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target query).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  cases query with
  | read transcript request => exact source_read_projection cfg rootIndex target world stop direction ordinal transcript request before ctx
  | view =>
    have law := word_query_source cfg rootIndex target world stop direction ordinal converted length .view before ctx held rfl
    simpa only [sourceWord, interpretedWord, interpret_query_run, Functor.map_map, Prod.map_def, id_eq] using law
  | low parsed query =>
    have law := word_query_source cfg rootIndex target world stop direction ordinal converted length (.low parsed query) before ctx held rfl
    simpa only [sourceWord, interpretedWord, interpret_query_run, Functor.map_map, Prod.map_def, id_eq] using law
  | kem handle =>
    have law := word_query_source cfg rootIndex target world stop direction ordinal converted length (.kem handle) before ctx held rfl
    simpa only [sourceWord, interpretedWord, interpret_query_run, Functor.map_map, Prod.map_def, id_eq] using law

private theorem restored_raw_read_run (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
      (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((readWord cfg.created cfg.credential target transcript request).run before))).run ctx =
      (fun reply => ((reply, afterRead before), ctx)) <$>
        simulateQ (implementation cfg.setup.source world stop direction ordinal + CellService.coins)
          (readAfterPolicy cfg.created cfg.credential target transcript request (maskNative before.1.1)) := by
  change (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
    (CellService.keyAt cfg.setup.source world (direction, ordinal)))
    (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      (simulateQ cellQueries ((readQuery cfg.created cfg.credential target transcript request).run before)))).run ctx = _
  rw [Component.source_cells]
  simp only [readQuery, StateT.run, bind_pure_comp, simulateQ_map, Functor.map_map]
  rfl

private theorem restored_read_agreement (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (clear : queryWithheld target (.read transcript request) before = false) :
    (sourceWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run (before, ctx) =
      (interpretedWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run (before, ctx) := by
  have law := read_word_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
    (CellService.keyAt cfg.setup.source world (direction, ordinal)) cfg.setup.source world stop direction ordinal
    cfg.created cfg.credential target transcript request before ctx clear
  have mapped := congrArg (fun actual => (fun result => (result.1.1, (afterRead before, ctx))) <$> actual) law
  rw [restored_raw_read_run] at mapped
  simp only [Functor.map_map] at mapped
  rw [interpretedWord, interpret_query_run]
  simp only [wordQueries]
  erw [restored_raw_read_run]
  simp only [sourceWord, StateT.run]
  erw [Functor.map_map]
  exact mapped.symm

/-- Away from the exact hidden-read marker, the source-only comparison and actual slot computation agree as COMPLETE Word/CTX computations, not by joining independent marginals. -/
theorem source_word_agreement
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (clear : queryWithheld target query before = false) :
    (sourceWord cfg rootIndex target world stop direction ordinal query).run (before, ctx) =
      (interpretedWord cfg rootIndex target world stop direction ordinal query).run (before, ctx) := by
  cases query with
  | read transcript request => exact restored_read_agreement cfg rootIndex target world stop direction ordinal transcript request before ctx clear
  | view => rfl
  | low parsed query => rfl
  | kem handle => rfl

/-- The source-only comparison restores the original complete native result/Word marginal for arbitrary adaptive Word work. Concrete query source and supported prefix laws are supplied internally; no unwithheld program or caller callback certificate occurs. -/
theorem source_program_projection {A : Type}
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    Prod.map id (fun state => projectState key state.2.2.cache state.1) <$>
      (simulateQ (sourceWord cfg rootIndex target world stop direction ordinal) work).run (before, ctx) =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target) work).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
    (sourceWord cfg rootIndex target world stop direction ordinal)
    ((CellService.impl cfg.setup.source world stop + CellService.coins).mapStateTBase
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target))
    (fun state => PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2 state.1)
    (fun state => projectState (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2.2.cache state.1)
    (fun query state prior => source_word_prefix cfg rootIndex target world stop direction ordinal query state.1 state.2 prior)
    (fun query state prior => source_word_projection cfg rootIndex target world stop direction ordinal converted length query state.1 state.2 prior)
    work (before, ctx) held

/-- The full changing Word/CTX prefix of the source comparison follows from the SAME supported adaptive run, with no statement about a separate marginal substituted for its reached CTX. -/
theorem source_program_prefix {A : Type}
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (result : A × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (sourceWord cfg rootIndex target world stop direction ordinal) work).run (before, ctx))) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2.2 result.2.1 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (sourceWord cfg rootIndex target world stop direction ordinal)
    (fun state => PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2 state.1)
    (fun query state prior => source_word_prefix cfg rootIndex target world stop direction ordinal query state.1 state.2 prior)
    work (before, ctx) held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpretedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpretedWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sourceWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sourceWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_read_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_read_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpretedWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sourceWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterRead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpretedWord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_read_projection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_projection includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_read_projection]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_agreement includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_projection includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_projection,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_program_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sourceWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpretedWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]
