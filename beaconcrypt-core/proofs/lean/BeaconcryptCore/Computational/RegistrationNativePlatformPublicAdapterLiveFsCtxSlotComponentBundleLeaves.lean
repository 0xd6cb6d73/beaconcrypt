-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCreateMarkers

/-! Actual Bundle queries forward the literal trusted callbacks and configured stateful writer. Concrete per-query laws supply the complete native marginal and same-supported combined Prefix internally for adaptive programs, retaining every returned platform state and original outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

variable (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The original Bundle callback sum forwards trusted requests and the configured writer on its actual reached platform state. -/
noncomputable def handler : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK) (ServiceM n source P KemSK)
  | .inl query => BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge query
  | .inr query => platformWork (writer query)

/-- Actual Bundle callback source retains the complete original native Word marginal, with all trusted and stateful writer facts supplied internally. -/
theorem handler_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((handler setup checks representation created selected pairs publicKey challenge writer query).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created
          selected pairs publicKey challenge writer query).run (projectState key ctx.2.cache before)) := by
  cases query with
  | inl query =>
      exact BeaconCreate.trusted_source setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal query before ctx held
  | inr query =>
      simpa only [Functor.map_map, id_map', handler,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH,
        RegistrationNativePlatformGenericBundle.Spec, OracleSpec.Range, OracleSpec.add_apply_inr] using
        congrArg (fun work => Prod.fst <$> work)
          (platform_work_source decode ctxCrypto key crypto world stop direction ordinal (writer query) before ctx)

/-- Every actual Bundle callback preserves full combined Prefix at its same supported result, including all optional writer replies and reached P states. -/
theorem handler_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((handler setup checks representation created selected pairs publicKey challenge writer query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | inl query =>
      exact BeaconCreate.trusted_prefix setup checks representation created selected pairs publicKey challenge
        decode ctxCrypto key crypto world stop direction ordinal query before ctx held result supported
  | inr query =>
      exact platform_work_prefix decode ctxCrypto key crypto world stop direction ordinal (writer query) before ctx held result supported

private theorem handler_interpreted_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    Prod.map id (fun state : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      projectState key state.2.2.cache state.1) <$>
      (interpret decode ctxCrypto key crypto world stop direction ordinal
        (handler setup checks representation created selected pairs publicKey challenge writer) query).run (before, ctx) =
      (nativeInterpret crypto world stop
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created
          selected pairs publicKey challenge writer) query).run (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    handler_source setup checks representation created selected pairs publicKey challenge writer
      decode ctxCrypto key crypto world stop direction ordinal query before ctx held

private theorem handler_interpreted_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Range query ×
      (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((interpret decode ctxCrypto key crypto world stop direction ordinal
      (handler setup checks representation created selected pairs publicKey challenge writer) query).run (before, ctx))) :
    PrefixInv key result.2.2 result.2.1 := by
  rw [interpret_query_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact handler_prefix setup checks representation created selected pairs publicKey challenge writer
    decode ctxCrypto key crypto world stop direction ordinal query before ctx held raw reached

/-- Every adaptive program over the actual Bundle callback sum restores the complete original native Word marginal; full changing CTX is retained separately by supported Prefix. -/
theorem handler_program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (handler setup checks representation created selected pairs publicKey challenge writer) work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created
          selected pairs publicKey challenge writer) work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret decode ctxCrypto key crypto world stop direction ordinal
        (handler setup checks representation created selected pairs publicKey challenge writer))
      (nativeInterpret crypto world stop
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH setup checks representation created
          selected pairs publicKey challenge writer))
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => handler_interpreted_prefix setup checks representation created selected pairs publicKey challenge writer
        decode ctxCrypto key crypto world stop direction ordinal query state.1 state.2 held)
      (fun query state held => handler_interpreted_source setup checks representation created selected pairs publicKey challenge writer
        decode ctxCrypto key crypto world stop direction ordinal query state.1 state.2 held)
      work (before, ctx) held)

/-- Actual adaptive Bundle callback programs derive their complete reached combined Prefix internally from the same concrete query results. -/
theorem handler_program_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (handler setup checks representation created selected pairs publicKey challenge writer) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret decode ctxCrypto key crypto world stop direction ordinal
      (handler setup checks representation created selected pairs publicKey challenge writer))
    (fun state => PrefixInv key state.2 state.1)
    (fun query state held => handler_interpreted_prefix setup checks representation created selected pairs publicKey challenge writer
      decode ctxCrypto key crypto world stop direction ordinal query state.1 state.2 held)
    work (before, ctx) held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.bundleHandlerH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_program_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconBundle.handler_prefix]
