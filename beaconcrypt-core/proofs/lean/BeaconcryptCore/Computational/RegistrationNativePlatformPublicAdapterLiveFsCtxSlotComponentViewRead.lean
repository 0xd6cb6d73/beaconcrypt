-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentLowWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotReadState

/-! Public views and arbitrary-transcript reads retain their original current-only mask and full lower poststate. Ordinary reads restore exact native replies; the selected hidden skipped material is withheld while the original side exposes that same material key. The actual read continuation and generic event reasoning remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
variable {budget : PqxdhDeploymentInterface.Budget}

/-- The actual public view is the original masked Get, embedded through the unchanged cell channel. -/
noncomputable def viewWord : ServiceM n source P KemSK (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle) :=
  cellWork viewQuery

/-- Actual reads accept every transcript and preserve the original policy and disclosure branch, withholding only a hidden selected skipped material. -/
noncomputable def readWord
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) :
    ServiceM n source P KemSK (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) :=
  cellWork (readQuery created credential target transcript request)

variable (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
variable (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem view_word_run (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (viewWord.run before))).run ctx =
      pure ((view (maskNative before.1.1), afterRead before), ctx) := by
  change (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries (viewQuery.run before)))).run ctx = _
  rw [Component.source_cells]
  simp only [viewQuery, StateT.run, simulateQ_pure, map_pure]
  rfl

/-- Actual public Get restores the full native reply/Word jointly with unchanged entire CTX, without an invariant or incoming-counter condition. -/
theorem view_word_source (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    let actualKey := CellService.keyAt crypto world (direction, ordinal)
    (fun result => ((result.1.1, projectState actualKey result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto actualKey)
        (simulateQ (evaluateCells crypto world stop direction ordinal) (viewWord.run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.viewQueryH.run
            (projectState actualKey ctx.2.cache before)) := by
  dsimp only
  change (fun result => ((result.1.1, projectState (CellService.keyAt crypto world (direction, ordinal))
    result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto (CellService.keyAt crypto world (direction, ordinal)))
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          (simulateQ cellQueries (viewQuery.run before)))).run ctx = _
  rw [Component.source_cells]
  have law := congrArg (fun actual => (fun result => (result, ctx)) <$> actual)
    (view_query_source crypto world stop direction ordinal ctx.2.cache before)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using law

/-- Every actual public Get preserves all prefix facts and old receipt cuts under its original current-only mask. -/
theorem view_word_prefix (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (viewWord.run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [view_word_run, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact BuildPreservation.mask_word_prefix key ctx before held

variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (transcript : List PqxdhDeploymentInterface.Entry)
variable (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)

private theorem read_word_run (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((readWord created credential target transcript request).run before))).run ctx =
      (fun reply => ((reply, afterRead before), ctx)) <$>
        simulateQ (implementation crypto world stop direction ordinal + CellService.coins)
          (readAfterPolicy created credential target transcript request (maskNative before.1.1)) := by
  change (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries ((readQuery created credential target transcript request).run before)))).run ctx = _
  rw [Component.source_cells]
  simp only [readQuery, StateT.run, bind_pure_comp, simulateQ_map, Functor.map_map]
  rfl

/-- Every actual read retains its complete original lower poststate and unchanged CTX for all reply branches, including stopped and optional None. -/
theorem read_word_prefix (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((readWord created credential target transcript request).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [read_word_run] at supported
  obtain ⟨actual, _reached, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact BuildPreservation.mask_word_prefix key ctx before held

/-- An unwithheld read restores its exact original reply and complete native Word jointly with unchanged CTX. The arbitrary transcript is retained literally; the local branch predicate is separate from final event transport. -/
theorem read_word_source (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (unwithheld : withheld target transcript request (maskNative before.1.1) = false) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((readWord created credential target transcript request).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target transcript request).run
            (projectState key ctx.2.cache before)) := by
  change (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          (simulateQ cellQueries ((readQuery created credential target transcript request).run before)))).run ctx = _
  rw [Component.source_cells]
  have law := congrArg (fun actual => (fun result => (result, ctx)) <$> actual)
    (read_query_source crypto world stop direction ordinal key ctx.2.cache created credential target transcript request before unwithheld)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using law

/-- A withheld selected skipped read has the same complete lower poststate on both sides. The original side discloses the exact interpreted material key while the slot reply is stopped; no key-equality test classifies aliases. -/
theorem read_word_withheld (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (stopped : withheld target transcript request (maskNative before.1.1) = true) :
    ∃ nonce : PqxdhFullSecretInputKdf.NonceOutput,
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((readWord created credential target transcript request).run before))).run ctx =
        pure ((.stopped, afterRead before), ctx) ∧
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH created credential target transcript request).run
          (projectState key ctx.2.cache before)) =
        pure (materialReply (.Some (RawCtxSelectedMessageKey.interpret key (.hidden nonce))),
          projectState key ctx.2.cache (afterRead before)) := by
  obtain ⟨nonce, slot, native⟩ := read_query_withheld crypto world stop direction ordinal key ctx.2.cache
    created credential target transcript request before stopped
  refine ⟨nonce, ?_, native⟩
  change (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      (simulateQ cellQueries ((readQuery created credential target transcript request).run before)))).run ctx = _
  rw [Component.source_cells, slot, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.viewWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.viewWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_withheld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_withheld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.viewWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.viewQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.readQuery]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.view_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_withheld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.read_query_withheld,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]
