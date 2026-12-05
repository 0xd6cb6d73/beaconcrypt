-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconControl

/-! Application copying follows the actual original Rust result. A present copy runs the typed installer once, then either publishes the local established phase or performs the distinct physical abort. Complete detached local fields, observations, reached Word and CTX are retained through the actual binds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual installation result alone selects local publication or the original physical abort. -/
noncomputable def installSuffix (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool) : InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes)) :=
  if installed then
    (fun _ => .ok (some (TranscriptAuthParts.absSlice copied))) <$>
      phaseBase index (.established ⟨completed.control, completed.binding, completed.application⟩)
  else rejectedBase owner (.ok none : RustM (Option Pqxdh.Bytes))

/-- Literal application copying precedes the single typed installation and retains every original Rust or refusal path. -/
noncomputable def installContinuation (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) :
    InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes)) :=
  match CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok copied => do
      let shell : BeaconShell := ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
      let installed ← beaconInstallBase owner.worldOwner shell completed.kernel
      installSuffix index owner completed copied installed

private theorem interpreted_bind_run {A B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : InitialOpening.BeaconM n source P KemSK A)
    (next : A → InitialOpening.BeaconM n source P KemSK B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((work >>= next).run owners).run environment).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              (((work.run owners).run environment).run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((((next result.1.1.1.1).run result.1.1.1.2).run result.1.1.2).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

private noncomputable def nativeInstallSuffix (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (copied : alloc.vec.Vec U8) (installed : Bool) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.BM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (Option Pqxdh.Bytes)) :=
  if installed then
    (fun _ => .ok (some (TranscriptAuthParts.absSlice copied))) <$>
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconPhaseH index
        (.established ⟨completed.control, completed.binding, completed.application⟩)
  else RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRejectedH owner (.ok none : RustM (Option Pqxdh.Bytes))

/-- Original result-selected publication or physical abort restores complete native local, observed, Word and unchanged CTX state from the local incoming prefix. -/
theorem install_suffix_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((installSuffix index owner completed copied installed).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((nativeInstallSuffix index owner (InitialOpening.mapCompleted (projectKernel key) completed)
            copied installed).run owners).run (projectEnv key ctx.2.cache environment)).run
              (before.1, projectState key ctx.2.cache before.2)) := by
  cases installed with
  | false =>
      exact rejected_base_source decode ctxCrypto key crypto world stop direction ordinal
        owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held
  | true => rfl

/-- Actual publication or physical rejection preserves the complete supported prefix and detached markers from the same reached local state. -/
theorem install_suffix_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (copied : alloc.vec.Vec U8) (installed : Bool)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((installSuffix index owner completed copied installed).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  cases installed with
  | false =>
      exact rejected_base_prefix decode ctxCrypto key crypto world stop direction ordinal
        owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment before ctx held localMarkers result supported
  | true =>
      simp only [installSuffix, ite_true, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩

/-- Every actual copy and installation outcome derives its complete reached prefix and marker locality internally from the incoming local fields. -/
theorem install_continuation_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((installContinuation index owner completed).run owners).run environment).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 ∧
      Cache.SourceLocal key result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
      simp only [installContinuation, copied, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | div =>
      simp only [installContinuation, copied, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | ok bytes =>
      simp only [installContinuation, copied] at supported
      rw [interpreted_bind_run] at supported
      obtain ⟨head, headSupport, tailSupport⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have post := beacon_install_base_prefix decode ctxCrypto key crypto world stop direction ordinal
        owner.worldOwner ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
        completed.kernel owners environment before ctx held localMarkers head headSupport
      exact install_suffix_prefix decode ctxCrypto key crypto world stop direction ordinal
        index owner completed bytes head.1.1.1.1 head.1.1.1.2 head.1.1.2 head.1.2 head.2
        post.1 post.2 result tailSupport

private abbrev NativeControlResult (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  (((A × RegistrationNativeBeaconFrontend.State source) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
    (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)

private def projectControl {A : Type} (key : CtxKey)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    NativeControlResult n source P KemSK A :=
  ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
    (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)

/-- The literal application-copy and single-install continuation restores complete native local, observed and Word state plus full CTX, deriving each reached callback condition internally. -/
theorem install_continuation_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (localMarkers : Cache.SourceLocal key before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    (fun result => ((((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((installContinuation index owner completed).run owners).run environment).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH index owner
            (InitialOpening.mapCompleted (projectKernel key) completed)).run owners).run
              (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  cases copied : CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | fail error =>
      simp only [installContinuation, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH,
        InitialOpening.mapCompleted, copied]
      rfl
  | div =>
      simp only [installContinuation, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH,
        InitialOpening.mapCompleted, copied]
      rfl
  | ok bytes =>
      simp only [installContinuation, copied]
      rw [interpreted_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((((beaconInstallBase owner.worldOwner
            ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
            completed.kernel).run owners).run environment).run before))).run ctx
      let next : NativeControlResult n source P KemSK Bool →
          ProbComp (NativeControlResult n source P KemSK (RustM (Option Pqxdh.Bytes))) :=
        fun actual => (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((((nativeInstallSuffix index owner (InitialOpening.mapCompleted (projectKernel key) completed)
              bytes actual.1.1.1.1).run actual.1.1.1.2).run actual.1.1.2).run actual.1.2)
      have headSource : projectControl key <$> head = _ :=
        beacon_install_base_source decode ctxCrypto key crypto world stop direction ordinal
          owner.worldOwner ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
          completed.kernel owners environment before ctx
      calc
        _ = (projectControl key <$> head) >>= next := by
          rw [bind_map_left]
          apply OracleComp.bind_congr_of_forall_mem_support
          intro actual supported
          have post := beacon_install_base_prefix decode ctxCrypto key crypto world stop direction ordinal
            owner.worldOwner ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
            completed.kernel owners environment before ctx held localMarkers actual supported
          exact install_suffix_source decode ctxCrypto key crypto world stop direction ordinal
            index owner completed bytes actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2 post.1
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconInstallH,
            InitialOpening.mapCompleted, copied, StateT.run_bind, simulateQ_bind, map_bind]
          apply bind_congr
          intro actual
          cases actual.1.1.1 <;>
            simp only [nativeInstallSuffix, Bool.false_eq_true, ite_false, ite_true, bind_pure_comp]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installSuffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installSuffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installContinuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installContinuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installSuffix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.phaseBase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejectedBase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installSuffix excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installContinuation includes [
  CoreModels.alloc.slice.Slice.to_vec,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconInstallBase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installSuffix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.installContinuation excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.rejected_base_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_continuation_source includes [
  OracleComp.bind_congr_of_forall_mem_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_install_base_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.install_suffix_source]
