-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSigning
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInterpret

/-! Actual response signing in component mode retains the original once-precharged response hash, credential sampler and post-reply signing receipt. Every reached Word/CTX field is preserved; actual support supplies post-prefix facts under only the local incoming compiler invariant. Complete adaptive interpretation is reassociated exactly for the existing invariant-gated publication APIs, without dropping either state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK J : Type} {spec : OracleSpec J}

private theorem signing_state_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The literal attempt update retains every full original Word coordinate and all CTX state in component mode. -/
theorem signing_receipt_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (receipt : RegistrationSigningShared.Receipt) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((signingReceipt receipt).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH fun current => pure ((),
          { current with server := { current.server with world :=
            { current.server.world with signing := current.server.world.signing ++ [receipt] } } })).run
              (projectState key ctx.2.cache before)) := by
  simp only [signingReceipt, StateT.run, simulateQ_pure, signing_state_pure_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
    StateT.run, map_pure, simulateQ_pure]
  rfl

private def sourceSigningState (receipt : RegistrationSigningShared.Receipt)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (({ before.1.1 with server := { before.1.1.server with world :=
    { before.1.1.server.world with signing := before.1.1.server.world.signing ++ [receipt] } } }, before.1.2), before.2)

private theorem signing_state_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (receipt : RegistrationSigningShared.Receipt) (before : State n source P KemSK) :
    projectState key cache (signingState receipt before) =
      sourceSigningState receipt (projectState key cache before) := rfl

private theorem signing_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Every actual signing request retains its original full Word reply/state and complete CTX bookkeeping. -/
theorem signing_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source) (query : RegistrationSigningShared.Spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((signing credential query).run before))).run ctx =
    (fun result => (result, afterSigning query ctx result.2)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential query).run
          (projectState key ctx.2.cache before)) := by
  cases query with
  | hash request =>
      exact response_hash_source decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationInputs.hashBytes request) before ctx held
  | sign request payload digest =>
      simp only [signing, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH,
        afterSigning, StateT.run_bind, StateT.run_pure]
      simp only [signingReceipt, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
        StateT.run, map_pure, bind_pure_comp]
      simp only [simulateQ_map, signing_state_map_apply, Functor.map_map, signing_state_source]
      simpa only [StateT.run, Functor.map_map, sourceSigningState] using congrArg
        (fun actual => (fun result : (RegistrationSigningShared.SignReply ×
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
          ((result.1.1, sourceSigningState
            ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes result.1.1⟩, digest⟩ result.1.2),
            result.2)) <$> actual)
        (sampled_word_source decode ctxCrypto key crypto world stop direction ordinal
          (RegistrationNativeMldsa.owned source credential request) before ctx)

/-- Every actual signing query derives its full post-prefix from the original sampler or shared hash support. -/
theorem signing_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source) (query : RegistrationSigningShared.Spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RegistrationSigningShared.Spec.Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((signing credential query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | hash request =>
      exact response_hash_prefix decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationInputs.hashBytes request) before ctx held result supported
  | sign request payload digest =>
      simp only [signing, StateT.run_bind, StateT.run_pure] at supported
      simp only [signingReceipt, StateT.run, bind_pure_comp] at supported
      simp only [map_pure, bind_pure_comp, simulateQ_map, signing_state_map_apply, support_map] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact signing_state_prefix key _ raw.1.2 raw.2
        (sampled_word_prefix decode ctxCrypto key crypto world stop direction ordinal
          (RegistrationNativeMldsa.owned source credential request) before ctx held raw reached)

/-- Source-only interpretation retains the full Word, known index, selected/ordinary histories and authoritative cache. -/
noncomputable def interpret
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) :
    QueryImpl spec (StateT (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) ProbComp) :=
  ((Component.source decode ctxCrypto key).mapStateTBase
    ((evaluateCells crypto world stop direction ordinal).mapStateTBase implementation)).flattenStateT

/-- A single source-interpreted query differs only by the exact full-state tuple reassociation. -/
theorem interpret_query_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (query : spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (interpret decode ctxCrypto key crypto world stop direction ordinal implementation query).run (before, ctx) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal) ((implementation query).run before))).run ctx := rfl

/-- Full adaptive interpretation retains the exact nested result and both complete states under inverse reassociation. -/
theorem interpret_program_run {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (work : OracleComp spec A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((simulateQ implementation work).run before))).run ctx =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (interpret decode ctxCrypto key crypto world stop direction ordinal implementation) work).run
          (before, ctx) := by
  simpa only [interpret, QueryImpl.simulateQ_mapStateTBase_run] using
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (Component.source decode ctxCrypto key)
      ((evaluateCells crypto world stop direction ordinal).mapStateTBase implementation) work before ctx)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_receipt_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_receipt_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.response_hash_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.sampled_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_state_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_query_run includes [
  QueryImpl.flattenStateT,
  QueryImpl.mapStateTBase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.interpret_program_run includes [
  QueryImpl.simulateQ_mapStateTBase_run,
  OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_receipt_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched]
