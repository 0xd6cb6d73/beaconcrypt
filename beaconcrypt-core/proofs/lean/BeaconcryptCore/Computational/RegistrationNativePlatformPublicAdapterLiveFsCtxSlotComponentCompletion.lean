-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInstallation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialInv
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialPrivateSource

/-! Actual publication and installation continue every original first-record outcome under component interpretation. Concrete actual callbacks discharge the source and complete supported-prefix facts internally at the reached Word/CTX states. Source comparisons are complete projected Word marginals; the component's full reached CTX remains separately present in exact runs and support. Original Rust/control/encoding/marker/charge behavior and opaque kernels remain, without a body/source/poststate certificate or selected nonce admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual publication-to-install sequence restores the complete original Word from its reached cache, using only the internally supplied local prefix. -/
theorem publish_install_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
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
  simp only [publishInstall, StateT.run_bind, simulateQ_bind, map_bind]
  rw [← Publication.publish_project_source decode ctxCrypto key crypto world stop direction ordinal
    credential writer (projectKernel key) response before ctx held]
  simp only [bind_map_left]
  apply bind_congr
  intro published
  have installed := Installation.after_source decode ctxCrypto key crypto world stop direction ordinal
    control published.1.1 published.1.2 published.2
  simpa [Functor.map_map, Prod.map_def] using congrArg (fun actual => Prod.fst <$> actual) installed

/-- The actual publication-to-install sequence derives all supported post-prefix facts through its genuine reached states. -/
theorem publish_install_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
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
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((publishInstall credential writer control response).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [publishInstall, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨published, reached, continued⟩ := supported
  exact Installation.after_prefix decode ctxCrypto key crypto world stop direction ordinal
    control published.1.1 published.1.2 published.2
    (Publication.publish_prefix decode ctxCrypto key crypto world stop direction ordinal
      credential writer response before ctx held published reached) result continued

/-- The actual first-record continuation restores its complete source Word while keeping component refusal distinct from every original Rust result. -/
theorem after_record_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((afterRecord credential writer control outcome).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((sourceAfterRecord credential writer control (Initial.projectResult (projectKernel key) outcome)).run
          (projectState key ctx.2.cache before)) := by
  cases outcome with
  | none => simp [afterRecord, sourceAfterRecord, Initial.projectResult]
  | some written => cases written with
    | fail error | div =>
        simp [afterRecord, sourceAfterRecord, Initial.projectResult,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust]
    | ok value => cases value with
      | Err previous =>
          simp [afterRecord, sourceAfterRecord, Initial.projectResult,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful]
      | Ok response =>
          have mapped := congrArg (fun distribution => Prod.map some id <$> distribution)
            (publish_install_source decode ctxCrypto key crypto world stop direction ordinal
              credential writer control response before ctx held)
          simpa [afterRecord, sourceAfterRecord, Initial.projectResult,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
            Functor.map_map, Prod.map_def] using mapped

/-- Every actual continuation outcome preserves the complete local prefix, including component refusal and all pure original failure branches. -/
theorem after_record_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((afterRecord credential writer control outcome).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases outcome with
  | none =>
      simp only [afterRecord, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | some written => cases written with
    | fail error | div =>
        simp only [afterRecord, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
    | ok value => cases value with
      | Err previous =>
          simp only [afterRecord, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
          subst result
          exact held
      | Ok response =>
          simp only [afterRecord, StateT.run_map, simulateQ_map, support_map] at supported
          obtain ⟨raw, reached, rfl⟩ := supported
          exact publish_install_prefix decode ctxCrypto key crypto world stop direction ordinal
            credential writer control response before ctx held raw reached

/-- Exact interpreted sequencing retains the actual first-stage reply, reached Word and entire CTX state before the suffix. -/
private theorem from_initial_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((fromInitial decode allocation recordWriter credential writer control value).run before))).run ctx =
      (do
        let record ← (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((Initial.wordClient decode allocation recordWriter value).run before))).run ctx
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((afterRecord credential writer control record.1.1).run record.1.2))).run record.2) := by
  simp only [fromInitial, StateT.run_bind, simulateQ_bind]

/-- The actual complete first-record/publication/install execution derives its component post-prefix from the same supported stages internally. -/
theorem from_initial_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((fromInitial decode allocation recordWriter credential writer control value).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [from_initial_run] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨record, recordSupported, continued⟩ := supported
  exact after_record_prefix decode ctxCrypto key crypto world stop direction ordinal
    credential writer control record.1.1 record.1.2 record.2
    (Component.initial_word_client_prefix decode ctxCrypto key crypto world stop direction ordinal
      allocation recordWriter value before ctx held record recordSupported) result continued

/-- After the exact actual first stage, source restoration of the suffix uses its reached complete Word and internally derived prefix. -/
private theorem from_initial_suffix_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((fromInitial decode allocation recordWriter credential writer control value).run before))).run ctx =
      (((fun result => (Initial.projectResult (projectKernel key) result.1.1,
        projectState key result.2.2.cache result.1.2)) <$>
        (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((Initial.wordClient decode allocation recordWriter value).run before))).run ctx) >>= fun record =>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((sourceAfterRecord credential writer control record.1).run record.2)) := by
  rw [from_initial_run, map_bind, bind_map_left]
  apply bind_congr_of_forall_mem_support
  intro record recordSupported
  exact after_record_source decode ctxCrypto key crypto world stop direction ordinal
    credential writer control record.1.1 record.1.2 record.2
    (Component.initial_word_client_prefix decode ctxCrypto key crypto world stop direction ordinal
      allocation recordWriter value before ctx held record recordSupported)

variable {I Reader Response : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

private theorem source_present_bind
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (world : CellService.World) (stop : Direction → Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (fun result => (some result.1, result.2)) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((sourceFromInitial setup codec view failure allocation erased recordWriter credential writer control value).run before) =
      (((fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (Initial.nativeWriter recordWriter) value).run before)) >>= fun record =>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((sourceAfterRecord credential writer control record.1).run record.2)) := by
  simp only [bind_map_left, sourceFromInitial,
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead,
    RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead,
    StateT.run_bind, simulateQ_bind, bind_assoc, map_bind]
  apply bind_congr
  intro record
  rw [source_after_record_some]
  simp only [StateT.run_map, simulateQ_map, StateT.run_bind, simulateQ_bind, map_bind]


/-- Every actual material constructor restores the complete original initial-record, publication and installation source marginal without nonce admission or freshness. -/
theorem from_initial_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((fromInitial decode allocation recordWriter credential writer control
            value).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((sourceFromInitial setup codec view failure allocation erased recordWriter credential writer control
            (Initial.sourcePending (projectKernel key) key value)).run
              (projectState key ctx.cache before)) := by
  rw [from_initial_suffix_source decode setup.source.crypto key setup.source world stop direction ordinal
    allocation recordWriter credential writer control value before (next, ctx) held]
  rw [Component.initial_private_source setup codec view converted failure length decode
    world stop direction ordinal allocation erased recordWriter (projectKernel key) key value before next ctx held]
  exact (source_present_bind setup codec view failure allocation erased recordWriter credential writer control
    (Initial.sourcePending (projectKernel key) key value) world stop (projectState key ctx.cache before)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_project_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Publication.publish_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.publish_install_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.sourceAfterRecord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_word_client_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_private_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.after_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Completion.from_initial_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_hidden_fresh_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_hidden_fresh_source]
