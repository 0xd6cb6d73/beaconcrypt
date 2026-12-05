-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentSigning
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentPlatformWriters
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPublicationResult

/-! Actual publication supplies its own signing/encoding callback laws and literal extracted AST under component interpretation. Existing invariant-gated projection closes adaptive source equality for the complete projected Word marginal while actual combined-state support preserves the full Word/CTX prefix separately. Every opaque kernel/Rust/optional/control/binding/encoding field remains; no caller body/source/poststate certificate or selected nonce admission appears. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E K L : Type}

/-- Each actual publication query restores its full original Word from the reached CTX cache under the local initialized prefix. -/
theorem query_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    Prod.map id (fun state : State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
      projectState key state.2.2.cache state.1) <$>
      (interpret decode ctxCrypto key crypto world stop direction ordinal (queries credential writer) query).run
        (before, ctx) =
      (nativeInterpret crypto world stop (nativeQueries credential writer) query).run
        (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simp only [Functor.map_map, Prod.map_def, id_eq]
  cases query with
  | inl query =>
      simpa [queries, nativeQueries, Functor.map_map] using congrArg (fun actual => Prod.fst <$> actual)
        (signing_source decode ctxCrypto key crypto world stop direction ordinal
          credential query before ctx held)
  | inr view =>
      simpa [queries, nativeQueries, Functor.map_map] using congrArg (fun actual => Prod.fst <$> actual)
        (encode_response_source decode ctxCrypto key crypto world stop direction ordinal
          writer view before ctx)

/-- Every actual publication query preserves the complete local prefix at its genuine reached combined state. -/
theorem query_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec.Range query × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support
      ((interpret decode ctxCrypto key crypto world stop direction ordinal (queries credential writer) query).run
        (before, ctx))) :
    PrefixInv key result.2.2 result.2.1 := by
  rw [interpret_query_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  cases query with
  | inl query =>
      exact signing_prefix decode ctxCrypto key crypto world stop direction ordinal
        credential query before ctx held raw reached
  | inr view =>
      exact encode_response_prefix decode ctxCrypto key crypto world stop direction ordinal
        writer view before ctx held raw reached

/-- Every adaptive program over the actual publication callbacks restores its complete original Word from the internal prefix invariant. -/
theorem program_source {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (queries credential writer) work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (nativeQueries credential writer) work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret decode ctxCrypto key crypto world stop direction ordinal (queries credential writer))
      (nativeInterpret crypto world stop (nativeQueries credential writer))
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => query_prefix decode ctxCrypto key crypto world stop direction ordinal
        credential writer query state.1 state.2 held)
      (fun query state held => query_source decode ctxCrypto key crypto world stop direction ordinal
        credential writer query state.1 state.2 held)
      work (before, ctx) held)

/-- Every actual adaptive publication-query program derives its supported complete post-prefix internally. -/
theorem program_prefix {A : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.Spec A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (queries credential writer) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret decode ctxCrypto key crypto world stop direction ordinal (queries credential writer))
    (fun state => PrefixInv key state.2 state.1)
    (fun query state held => query_prefix decode ctxCrypto key crypto world stop direction ordinal
      credential writer query state.1 state.2 held)
    work (before, ctx) held raw reached
private theorem native_work (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    simulateQ (nativeQueries (n := n) (KemSK := KemSK) credential writer) (work pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH
          (n := n) (P := P) (KemSK := KemSK) credential)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH
          (n := n) (source := source) (KemSK := KemSK) writer) pending := by
  simpa only [nativeQueries] using
    (work_interpret (nativeQueries (n := n) (KemSK := KemSK) credential writer) pending)

/-- The literal private publication body restores every original result and reached Word using only its local incoming prefix. -/
theorem publish_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((publish credential writer pending).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer) pending).run
            (projectState key ctx.2.cache before)) := by
  rw [← publish_fold, ← native_work]
  exact program_source decode ctxCrypto key crypto world stop direction ordinal
    credential writer (work pending) before ctx held

/-- The actual private publication controller derives its full supported post-prefix from its own fixed original AST. -/
theorem publish_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K (alloc.vec.Vec U8))
      pqxdh.ServerState) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((publish credential writer pending).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [← publish_fold] at supported
  exact program_prefix decode ctxCrypto key crypto world stop direction ordinal
    credential writer (work pending) before ctx held result supported
/-- The actual private-publication source retains an arbitrary complete source kernel projection and every original Word field. -/
theorem publish_project_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (project : K → L) (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result =>
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPublished project) result.1.1,
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((publish credential writer pending).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer)
          (Initial.projectResponse project pending)).run (projectState key ctx.2.cache before)) := by
  have full := publish_source decode ctxCrypto key crypto world stop direction ordinal
    credential writer (Initial.projectResponse project pending) before ctx held
  rw [publish_project] at full
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map] using full

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_project_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_project_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.signing_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.encode_response_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_fold,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_fold,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_project_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_project,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.program_project,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.program_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.query_prefix]
