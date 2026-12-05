-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInstallPublication

/-! The actual publication body is followed by the original all-outcome insertion controller. An internal two-callback syntax is interpreted away into those same closed implementations; the existing invariant-gated full-state projection theorem uses their actual query laws and reached-state preservation. There is no new runtime primitive, caller body certificate, state reset or extra administrative charge. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private abbrev Published :=
  RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel (alloc.vec.Vec U8)
private abbrev PublishResult := RustM (core.result.Result Published pqxdh.ServerState)
private abbrev Result := RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)
private abbrev PublishSpec := RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel →ₒ PublishResult
private abbrev InstallSpec := (pqxdh.ServerState × PublishResult) →ₒ Result
private abbrev Spec := PublishSpec + InstallSpec

private noncomputable def queries (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Spec (ServiceM n source P KemSK)
  | .inl response => Publication.publish (n := n) (KemSK := KemSK) credential writer response
  | .inr request => Installation.after (n := n) (source := source) (P := P) (KemSK := KemSK) request.1 request.2

private noncomputable def nativeQueries (key : CtxKey) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl Spec (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inl response => RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer) response
  | .inr request => RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH request.1
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (Publication.projectPublished (projectKernel key)) request.2)

private theorem query_source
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
      (nativeInterpret crypto world stop (nativeQueries key credential writer) query).run
        (projectState key ctx.2.cache before) := by
  rw [interpret_query_run, native_interpret_query_run]
  simp only [Functor.map_map, Prod.map_def, id_eq]
  cases query with
  | inl response =>
      simpa [queries, nativeQueries] using
        (Publication.publish_source real decode ctxCrypto key crypto world stop direction ordinal
          credential writer response before ctx held)
  | inr request =>
      simpa [queries, nativeQueries, Functor.map_map] using congrArg (fun actual => Prod.fst <$> actual)
        (Installation.after_source real decode ctxCrypto key crypto world stop direction ordinal
          request.1 request.2 before ctx)

private theorem query_prefix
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
  | inl response =>
      exact Publication.publish_prefix real decode ctxCrypto key crypto world stop direction ordinal
        credential writer response before ctx held raw reached
  | inr request =>
      exact Installation.after_prefix real decode ctxCrypto key crypto world stop direction ordinal
        request.1 request.2 before ctx held raw reached

private theorem program_source {A : Type}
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
        ((simulateQ (nativeQueries key credential writer) work).run (projectState key ctx.2.cache before)) := by
  rw [interpret_program_run, ← native_interpret_program_run]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    (OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
      (interpret real decode ctxCrypto key crypto world stop direction ordinal (queries credential writer))
      (nativeInterpret crypto world stop (nativeQueries key credential writer))
      (fun state => PrefixInv key state.2 state.1)
      (fun state => projectState key state.2.2.cache state.1)
      (fun query state held => query_prefix real decode ctxCrypto key crypto world stop direction ordinal
        credential writer query state.1 state.2 held)
      (fun query state held => query_source real decode ctxCrypto key crypto world stop direction ordinal
        credential writer query state.1 state.2 held)
      work (before, ctx) held)

private theorem program_prefix {A : Type}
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

private def work (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel) : OracleComp Spec Result := do
  let published ← Spec.query (.inl response)
  Spec.query (.inr (control, published))

/-- Execute the literal original publication body followed by its original all-outcome insertion continuation. -/
noncomputable def publishInstall (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel) :
    ServiceM n source P KemSK
      (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) := do
  let published ← Publication.publish credential writer response
  Installation.after control published

private theorem work_run (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel) :
    simulateQ (queries (n := n) (KemSK := KemSK) credential writer) (work control response) =
      publishInstall credential writer control response := by
  simp [work, simulateQ_bind, queries, publishInstall]

private theorem native_work_run (key : CtxKey) (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel) :
    simulateQ (nativeQueries (n := n) (KemSK := KemSK) key credential writer) (work control response) =
      (do
        let published ← RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer)
          (Initial.projectResponse (projectKernel key) response)
        RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control published) := by
  simp [work, simulateQ_bind, nativeQueries,
    Publication.program_project, bind_map_left]

/-- The actual publication-to-install sequence restores the complete original Word from its reached cache, using only the internally supplied local prefix. -/
theorem publish_install_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((publishInstall credential writer control response).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((do
          let published ← RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer)
            (Initial.projectResponse (projectKernel key) response)
          RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control published).run
              (projectState key ctx.2.cache before)) := by
  rw [← work_run, ← native_work_run]
  exact program_source real decode ctxCrypto key crypto world stop direction ordinal
    credential writer (work control response) before ctx held

/-- The actual publication-to-install sequence derives all supported post-prefix facts through its genuine reached states. -/
theorem publish_install_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((publishInstall credential writer control response).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [← work_run] at supported
  exact program_prefix real decode ctxCrypto key crypto world stop direction ordinal
    credential writer (work control response) before ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publishInstall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publishInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publishInstall includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publishInstall excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_source includes [
  OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_prefix includes [
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Publication.publish_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_prefix]
