-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInstallPublication

/-! Actual typed installation and every publication insertion gate retain their original one administrative charge, all refusal/Rust outcomes and complete reached Word/CTX under component interpretation. The installer has no CTX query: its exact pure computation internally transfers the existing source law, without a body/source/frame/poststate premise. Local incoming Prefix alone supplies supported preservation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K Encoded : Type}

private theorem install_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem install_interpretation
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((installKernelWord keyId binding kernel).run before))).run ctx =
    (simulateQ (Known.source true decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((installKernelWord keyId binding kernel).run before))).run ctx := by
  rw [installKernelWord, world_work_run]
  simp only [StateT.run, simulateQ_pure, map_pure, install_pure_apply]

/-- Actual typed Server installation restores the complete charged Word and unchanged CTX state in component mode, without caller frame conditions. -/
theorem install_kernel_word_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((installKernelWord keyId binding kernel).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH keyId binding
          (projectKernel key kernel)).run (projectState key ctx.2.cache before)) := by
  rw [install_interpretation]
  exact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_source true decode ctxCrypto key crypto world stop direction ordinal
    keyId binding kernel before ctx

/-- The actual supported installation callback derives its post-prefix facts from its incoming local invariant alone. -/
theorem install_kernel_word_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((installKernelWord keyId binding kernel).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [install_interpretation] at supported
  exact BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_prefix true decode ctxCrypto key crypto world stop direction ordinal
    keyId binding kernel before ctx held result supported

namespace Installation
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation

private def finishInserted
    (reached : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending K Encoded)
    (inserted : Bool) : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) :=
  (⟨reached.previous, reached.next, reached.binding.assigned_key_id, reached.encoded⟩ :
    peer.PublicationFinish Encoded).finish inserted

private theorem program_run {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → StateT σ m Bool)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded)
    (before : σ) :
    (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program install control published).run before =
      match RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
      | .fail error => pure (.fail error, before)
      | .div => pure (.div, before)
      | .ok (.Err previous) => pure (.ok (.Err previous), before)
      | .ok (.Ok reached) => (fun result => (finishInserted reached result.1, result.2)) <$>
          (install reached.binding.assigned_key_id
            (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding) reached.kernel).run before := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  cases obtained : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error | div => rfl
  | ok value => cases value with
    | Err previous => rfl
    | Ok reached =>
        simp only [bind_pure_comp, StateT.run_map, finishInserted]

/-- The literal original insertion controller retains its complete source Word in component mode without a caller frame or source condition. -/
theorem install_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((install control published).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control
            (Publication.projectPublished (projectKernel key) published)).run (projectState key ctx.2.cache before)) := by
  rw [install, program_project, program_run, program_run]
  cases obtained : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error | div => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | ok value => cases value with
    | Err previous => simp only [simulateQ_pure, StateT.run_pure, map_pure]
    | Ok reached =>
        have actual := install_kernel_word_source decode ctxCrypto key crypto world stop direction ordinal
          reached.binding.assigned_key_id (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding)
          reached.kernel before ctx
        have mapped := congrArg (fun work =>
          (fun result => ((finishInserted reached result.1.1, result.1.2), result.2)) <$> work) actual
        simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using mapped

/-- The actual insertion gate derives its supported complete post-prefix through all original Rust and installation outcomes. -/
theorem install_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((install control published).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [install, program_run] at supported
  generalize gate : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published = outcome at supported
  cases outcome with
  | fail error | div =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | ok value => cases value with
    | Err previous =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
    | Ok reached =>
        simp only [simulateQ_map, StateT.run_map, support_map] at supported
        rcases supported with ⟨actual, actualSupport, rfl⟩
        exact install_kernel_word_prefix decode ctxCrypto key crypto world stop direction ordinal
          reached.binding.assigned_key_id (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding)
          reached.kernel before ctx held actual actualSupport

/-- All actual publication outcomes restore the original complete insertion continuation without a caller success or source condition. -/
theorem after_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((after control outcome).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH control
            (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
              (Publication.projectPublished (projectKernel key)) outcome)).run (projectState key ctx.2.cache before)) := by
  cases outcome with
  | fail error | div =>
      simp only [after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        StateT.run_pure, simulateQ_pure, map_pure]
  | ok value => cases value with
    | Err previous =>
        simp only [after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
          StateT.run_pure, simulateQ_pure, map_pure]
    | Ok published =>
        exact install_source decode ctxCrypto key crypto world stop direction ordinal control published before ctx

/-- The actual all-outcome publication continuation supplies complete post-prefix facts internally on every supported result. -/
theorem after_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((after control outcome).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases outcome with
  | fail error | div =>
      simp only [after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
        StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
  | ok value => cases value with
    | Err previous =>
        simp only [after, RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after,
          StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
    | Ok published =>
        exact install_prefix decode ctxCrypto key crypto world stop direction ordinal control published before ctx held result supported

end Installation
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.install_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.install_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.install_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_server_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_state_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.install_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.program_project]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.after_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Installation.install_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.install_kernel_word_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.selected_seal_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.Untouched]
