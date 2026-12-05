-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPublishInstall

/-! The first-record continuation keeps outer component refusal separate from every original Rust outcome. Present successful records enter the actual publication and insertion sequence; present failures return their original control without new effects. The source companion propagates the same optional bookkeeping and is exactly the original native continuation on present outcomes. -/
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

/-- Propagate the component's outer refusal separately and run the original suffix only for an actual successful record. -/
noncomputable def afterRecord (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) :
    ServiceM n source P KemSK
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :=
  match outcome with
  | none => pure none
  | some (.fail error) => pure (some (.fail error))
  | some .div => pure (some .div)
  | some (.ok (.Err previous)) => pure (some (.ok (.Err previous)))
  | some (.ok (.Ok response)) => some <$> publishInstall credential writer control response

/-- Source bookkeeping preserves outer refusal and otherwise executes the literal original native publication and insertion. -/
noncomputable def sourceAfterRecord (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (outcome : Initial.Result RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)
      (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState))) :=
  match outcome with
  | none => pure none
  | some (.fail error) => pure (some (.fail error))
  | some .div => pure (some .div)
  | some (.ok (.Err previous)) => pure (some (.ok (.Err previous)))
  | some (.ok (.Ok response)) => some <$> (do
      let published ← RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer) response
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control published)

/-- Every present original record outcome has exactly the original native all-outcome suffix, with no component-failure identification. -/
theorem source_after_record_some (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) pqxdh.ServerState)) :
    sourceAfterRecord (n := n) (KemSK := KemSK) credential writer control (some outcome) =
      some <$> (do
        let published ← RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult outcome
          (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.encodeResponseH writer))
        RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control published) := by
  cases outcome with
  | fail error | div =>
      simp [sourceAfterRecord, RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult,
        RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after]
  | ok value => cases value with
    | Err previous =>
        simp [sourceAfterRecord, RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult,
          RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after]
    | Ok response => rfl

/-- The actual first-record continuation restores its complete source Word while keeping component refusal distinct from every original Rust result. -/
theorem after_record_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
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
            (publish_install_source real decode ctxCrypto key crypto world stop direction ordinal
              credential writer control response before ctx held)
          simpa [afterRecord, sourceAfterRecord, Initial.projectResult,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
            RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
            Functor.map_map, Prod.map_def] using mapped

/-- Every actual continuation outcome preserves the complete local prefix, including component refusal and all pure original failure branches. -/
theorem after_record_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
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
          exact publish_install_prefix real decode ctxCrypto key crypto world stop direction ordinal
            credential writer control response before ctx held raw reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.afterRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.afterRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.sourceAfterRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.sourceAfterRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.source_after_record_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.source_after_record_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.afterRecord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.source_after_record_some includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResult]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.after_record_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Completion.publish_install_prefix]
