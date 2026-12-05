-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPublicationResult
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInstallWord

/-! The actual publication insertion gate carries the opaque kernel without inspecting it. Its literal missing/occupied/refused outcomes retain the reached complete Word, including the original single administrative charge on entered installation. Pure kernel maps preserve every control, binding and encoded field without an injectivity or source premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K L Encoded : Type}

private def projectPending (project : K → L)
    (value : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending K Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.Pending L Encoded :=
  ⟨value.previous, value.next, value.binding, project value.kernel, value.encoded⟩

private theorem unread_published (project : K → L)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native
      (fun _ : L => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)
      (Publication.projectPublished project published) =
    RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native
      (fun _ : K => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) published := rfl

private theorem begin_project (project : K → L) (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control
      (Publication.projectPublished project published) =
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectPending project)
        (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin
  rw [unread_published]
  generalize peer.begin_peer_insert control
    (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native
      (fun _ : K => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel) published) = outcome
  cases outcome with
  | fail error | div => rfl
  | ok value => cases value <;> rfl

/-- Every original insertion gate and finish commutes with an arbitrary opaque-kernel map under the same actual installer. -/
theorem program_project {m : Type → Type} [Monad m]
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → L → m Bool)
    (project : K → L) (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) :
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program install control
      (Publication.projectPublished project published) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
        (fun keyId binding kernel => install keyId binding (project kernel)) control published := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  rw [begin_project]
  cases obtained : RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin control published with
  | fail error | div => rfl
  | ok value => cases value <;> rfl

/-- All Rust publication outcomes retain their literal insertion behavior under a pure opaque-kernel map. -/
theorem after_project {m : Type → Type} [Monad m]
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → L → m Bool)
    (project : K → L) (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published K Encoded) pqxdh.ServerState)) :
    RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after install control
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (Publication.projectPublished project) outcome) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after
        (fun keyId binding kernel => install keyId binding (project kernel)) control outcome := by
  cases outcome with
  | fail error | div => rfl
  | ok value => cases value with
    | Err previous => rfl
    | Ok published => exact program_project install project control published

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

/-- The actual original publication insertion controller uses the original guard and exactly one entered typed installer. -/
noncomputable def install (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) :
    ServiceM n source P KemSK (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program installKernelWord control published

/-- The literal original insertion controller retains its complete source Word in both modes without a caller frame or source condition. -/
theorem install_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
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
        have actual := install_kernel_word_source real decode ctxCrypto key crypto world stop direction ordinal
          reached.binding.assigned_key_id (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding)
          reached.kernel before ctx
        have mapped := congrArg (fun work =>
          (fun result => ((finishInserted reached result.1.1, result.1.2), result.2)) <$> work) actual
        simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using mapped

/-- The actual insertion gate derives its supported complete post-prefix through all original Rust and installation outcomes. -/
theorem install_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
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
        exact install_kernel_word_prefix real decode ctxCrypto key crypto world stop direction ordinal
          reached.binding.assigned_key_id (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding)
          reached.kernel before ctx held actual actualSupport

/-- The original all-outcome publication continuation enters typed installation only on an actual successful publication. -/
noncomputable def after (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState)) :
    ServiceM n source P KemSK (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after installKernelWord control outcome

/-- All actual publication outcomes restore the original complete insertion continuation without a caller success or source condition. -/
theorem after_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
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
        exact install_source real decode ctxCrypto key crypto world stop direction ordinal control published before ctx

/-- The actual all-outcome publication continuation supplies complete post-prefix facts internally on every supported result. -/
theorem after_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published Kernel Encoded) pqxdh.ServerState))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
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
        exact install_prefix real decode ctxCrypto key crypto world stop direction ordinal control published before ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.program_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.program_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installKernelWord]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.program_project excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.after_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Installation.install_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_prefix]
