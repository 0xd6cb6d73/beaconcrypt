-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotAfterRecord

/-! The literal first-record client continues through the actual original publication and installation controllers. Its component refusal remains an outer optional result, separate from every original Rust outcome. Full interpreted sequencing and supported prefix preservation retain the reached Word and complete CTX state. Known and local fresh selected REAL source cases restore the original complete native body under the original conversion and length contracts; final initialized nonce stopping must discharge local freshness internally. -/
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
variable {I Reader Response : Type} {base : OracleSpec I}

/-- Run the literal first-record client once and continue each actual optional/Rust result through the original suffix. -/
noncomputable def fromInitial (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel) :
    ServiceM n source P KemSK
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) := do
  let record ← Initial.wordClient decode allocation recordWriter value
  afterRecord credential writer control record

/-- Exact interpreted sequencing retains the actual first-stage reply, reached Word and entire CTX state before the suffix. -/
theorem from_initial_run
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((fromInitial decode allocation recordWriter credential writer control value).run before))).run ctx =
      (do
        let record ← (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((Initial.wordClient decode allocation recordWriter value).run before))).run ctx
        (simulateQ (Known.source real decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((afterRecord credential writer control record.1.1).run record.1.2))).run record.2) := by
  simp only [fromInitial, StateT.run_bind, simulateQ_bind]

/-- The actual complete first-record/publication/install execution derives its REAL post-prefix from the same supported stages internally. -/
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
    (supported : result ∈ support ((simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((fromInitial decode allocation recordWriter credential writer control value).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [from_initial_run] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨record, recordSupported, continued⟩ := supported
  exact after_record_prefix true decode ctxCrypto key crypto world stop direction ordinal
    credential writer control record.1.1 record.1.2 record.2
    (Initial.word_client_prefix decode ctxCrypto key crypto world stop direction ordinal
      allocation recordWriter value before ctx held record recordSupported) result continued

/-- After the exact actual first stage, source restoration of the suffix uses its reached complete Word and internally derived prefix. -/
theorem from_initial_suffix_source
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
      (simulateQ (Known.source true decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((fromInitial decode allocation recordWriter credential writer control value).run before))).run ctx =
      (((fun result => (Initial.projectResult (projectKernel key) result.1.1,
        projectState key result.2.2.cache result.1.2)) <$>
        (simulateQ (Known.source true decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((Initial.wordClient decode allocation recordWriter value).run before))).run ctx) >>= fun record =>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((sourceAfterRecord credential writer control record.1).run record.2)) := by
  rw [from_initial_run, map_bind, bind_map_left]
  apply bind_congr_of_forall_mem_support
  intro record recordSupported
  exact after_record_source true decode ctxCrypto key crypto world stop direction ordinal
    credential writer control record.1.1 record.1.2 record.2
    (Initial.word_client_prefix decode ctxCrypto key crypto world stop direction ordinal
      allocation recordWriter value before ctx held record recordSupported)

variable [primitive : AdapterSealPrimitive.Operations]

/-- The original native private first-record, publication and typed-install body keeps every actual callback and complete reached state. -/
noncomputable def sourceFromInitial
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (value : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
    (Initial.nativeWriter recordWriter)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer)
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control value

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

/-- The complete known-material first-record, publication and installation body restores the original native body under only its incoming local prefix and original contracts. -/
theorem from_initial_known_source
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
    (material : ratchet.RatchetMaterial) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source true decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((fromInitial decode allocation recordWriter credential writer control
            {value with material := .known material}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((sourceFromInitial setup codec view failure allocation erased recordWriter credential writer control
            (Initial.sourcePending (projectKernel key) key {value with material := .known material})).run
              (projectState key ctx.cache before)) := by
  rw [from_initial_suffix_source decode setup.source.crypto key setup.source world stop direction ordinal
    allocation recordWriter credential writer control {value with material := .known material} before (next, ctx) held]
  rw [Initial.word_client_private_known_source setup codec view converted failure length true decode
    world stop direction ordinal allocation erased recordWriter (projectKernel key) key value material before next ctx held]
  exact (source_present_bind setup codec view failure allocation erased recordWriter credential writer control
    (Initial.sourcePending (projectKernel key) key {value with material := .known material})
    world stop (projectState key ctx.cache before)).symm

/-- The local fresh selected first-record body restores the complete original native sequence; initialized nonce stopping must supply its local freshness internally. -/
theorem from_initial_hidden_fresh_source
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
    (nonce : CtxNonce) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before)
    (fresh : nonce ∉ ctx.selected.1.usedNonces) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source true decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((fromInitial decode allocation recordWriter credential writer control
            {value with material := .hidden nonce}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((sourceFromInitial setup codec view failure allocation erased recordWriter credential writer control
            (Initial.sourcePending (projectKernel key) key {value with material := .hidden nonce})).run
              (projectState key ctx.cache before)) := by
  rw [from_initial_suffix_source decode setup.source.crypto key setup.source world stop direction ordinal
    allocation recordWriter credential writer control {value with material := .hidden nonce} before (next, ctx) held]
  rw [Initial.word_client_private_hidden_fresh_source setup codec view converted failure length decode
    world stop direction ordinal allocation erased recordWriter (projectKernel key) key value nonce before next ctx held fresh]
  exact (source_present_bind setup codec view failure allocation erased recordWriter credential writer control
    (Initial.sourcePending (projectKernel key) key {value with material := .hidden nonce})
    world stop (projectState key ctx.cache before)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.fromInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.fromInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_suffix_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.sourceFromInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.sourceFromInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_hidden_fresh_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_hidden_fresh_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.fromInitial excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.sourceFromInitial includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.nativeWriter]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_known_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_suffix_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_hidden_fresh_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_hidden_fresh_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.from_initial_suffix_source]
