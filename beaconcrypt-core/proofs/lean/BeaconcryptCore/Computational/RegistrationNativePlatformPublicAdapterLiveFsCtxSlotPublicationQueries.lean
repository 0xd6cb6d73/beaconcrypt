-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInterpret

/-! The actual publication query interface contains original signing and response encoding only. Its source projection and supported prefix facts are derived from the concrete checked callbacks and lifted by the existing invariant-gated VCVio API, retaining the complete projected Word. No caller whole-method/source/poststate certificate is an input. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The original response encoder returns every Rust and optional byte-vector outcome. -/
abbrev EncodeSpec : OracleSpec registration.SignedResponseView :=
  fun _ => RustM (core.option.Option (alloc.vec.Vec U8))

/-- The actual publication interface consists exactly of original signing and response encoding. -/
abbrev Spec := RegistrationSigningShared.Spec + EncodeSpec

/-- Execute only the actual checked signing and response-encoder callbacks. -/
noncomputable def queries (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Spec (ServiceM n source P KemSK)
  | .inl query => signing (n := n) (P := P) (KemSK := KemSK) credential query
  | .inr view => encodeResponse (n := n) (source := source) (KemSK := KemSK) writer view

/-- The same actual native publication callbacks retain their complete original Word state. -/
noncomputable def nativeQueries (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Spec (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH
      (n := n) (P := P) (KemSK := KemSK) credential query
  | .inr view => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH
      (n := n) (source := source) (KemSK := KemSK) writer view

/-- Each actual publication query restores its full original Word from the reached CTX cache under the local initialized prefix. -/
theorem query_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : Spec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    Prod.map id (fun state : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      projectState key state.2.2.cache state.1) <$>
      (interpret real decode ctxCrypto key crypto world stop direction ordinal (queries credential writer) query).run
        (before, ctx) =
      (nativeInterpret crypto world stop (nativeQueries credential writer) query).run
        (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simp only [Functor.map_map, Prod.map_def, id_eq]
  cases query with
  | inl query =>
      simpa [queries, nativeQueries, Functor.map_map] using congrArg (fun actual => Prod.fst <$> actual)
        (signing_source real decode ctxCrypto key crypto world stop direction ordinal
          credential query before ctx held)
  | inr view =>
      simpa [queries, nativeQueries, Functor.map_map] using congrArg (fun actual => Prod.fst <$> actual)
        (encode_response_source real decode ctxCrypto key crypto world stop direction ordinal
          writer view before ctx)

/-- Every actual publication query preserves the complete local prefix at its genuine reached combined state. -/
theorem query_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : Spec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : Spec.Range query × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support
      ((interpret real decode ctxCrypto key crypto world stop direction ordinal (queries credential writer) query).run
        (before, ctx))) :
    PrefixInv key result.2.2 result.2.1 := by
  rw [interpret_query_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  cases query with
  | inl query =>
      exact signing_prefix real decode ctxCrypto key crypto world stop direction ordinal
        credential query before ctx held raw reached
  | inr view =>
      exact encode_response_prefix real decode ctxCrypto key crypto world stop direction ordinal
        writer view before ctx held raw reached

/-- Every adaptive program over the actual publication callbacks restores its complete original Word from the internal prefix invariant. -/
theorem program_source {A : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp Spec A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (queries credential writer) work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (nativeQueries credential writer) work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret real decode ctxCrypto key crypto world stop direction ordinal (queries credential writer))
      (nativeInterpret crypto world stop (nativeQueries credential writer))
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => query_prefix real decode ctxCrypto key crypto world stop direction ordinal
        credential writer query state.1 state.2 held)
      (fun query state held => query_source real decode ctxCrypto key crypto world stop direction ordinal
        credential writer query state.1 state.2 held)
      work (before, ctx) held)

/-- Every actual adaptive publication-query program derives its supported complete post-prefix internally. -/
theorem program_prefix {A : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp Spec A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (queries credential writer) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret real decode ctxCrypto key crypto world stop direction ordinal (queries credential writer))
    (fun state => PrefixInv key state.2 state.1)
    (fun query state held => query_prefix real decode ctxCrypto key crypto world stop direction ordinal
      credential writer query state.1 state.2 held)
    work (before, ctx) held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.EncodeSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.EncodeSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.nativeQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.nativeQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.queries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encodeResponse]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.queries excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.encode_response_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.query_prefix]
