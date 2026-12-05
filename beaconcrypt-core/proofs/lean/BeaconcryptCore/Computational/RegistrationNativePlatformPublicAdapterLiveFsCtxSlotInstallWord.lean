-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPlatformWriters
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInstall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotResponseHash

/-! Actual typed Server installation keeps the original administrative charge, vacancy/missing-server refusal and full reached Word. The source kernel is reconstructed only by source projection. Every cache cut, old receipt, provider and root-cache field remains present, without caller source/frame/coherence conditions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The original typed installation callback applies its one internal administrative charge before its actual guards. -/
noncomputable def installKernelWord (keyId : U64) (binding : PeerBinding) (kernel : Kernel) :
    ServiceM n source P KemSK Bool :=
  worldWork fun before => pure (installServerKernel keyId binding kernel before)

private theorem replace_same_cut_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (record : RecordState n) (before : State n source P KemSK)
    (same : record.primitive.2 = before.1.1.server.world.world.primitive.2) :
    projectState key cache (replaceRecord record before) =
      replaceSourceRecord (projectRecord key cache record) (projectState key cache before) := by
  simp only [projectState, projectWord, projectNative, projectEnvironment, replaceRecord, replaceSourceRecord, same]

private theorem server_install_cut (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : RecordState n) :
    (installServerKernel keyId binding kernel before).2.primitive.2 = before.primitive.2 := by
  cases found : before.server with
  | none => simp [installServerKernel, chargeKind, found]
  | some existing =>
      simp only [installServerKernel, chargeKind, found]
      split <;> rfl

private theorem server_install_primitive (keyId : U64) (binding : PeerBinding) (kernel : Kernel) (before : RecordState n) :
    (installServerKernel keyId binding kernel before).2.primitive = (chargeKind .administrative before).primitive := by
  cases found : before.server with
  | none => simp [installServerKernel, chargeKind, found]
  | some existing =>
      simp only [installServerKernel, chargeKind, found]
      split <;> rfl

private theorem install_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Actual typed Server installation restores the complete charged Word and unchanged CTX state in both modes, without caller frame conditions. -/
theorem install_kernel_word_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((installKernelWord keyId binding kernel).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH keyId binding
          (projectKernel key kernel)).run (projectState key ctx.2.cache before)) := by
  rw [installKernelWord, world_work_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.installKernelH, source_world_work_run]
  simp only [StateT.run, simulateQ_pure, map_pure, install_pure_apply]
  rw [replace_same_cut_source key ctx.2.cache _ before
    (server_install_cut keyId binding kernel before.1.1.server.world.world)]
  have restored := congrArg (fun result : Bool × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n =>
    (pure ((result.1, replaceSourceRecord result.2 (projectState key ctx.2.cache before)), ctx) : ProbComp _))
    (install_server_source key ctx.2.cache keyId binding kernel before.1.1.server.world.world)
  have current : (projectState key ctx.2.cache before).1.1.server.world.world =
      projectRecord key ctx.2.cache before.1.1.server.world.world := rfl
  simpa only [Prod.map_def, id_eq, current] using restored

/-- Every actual typed installation outcome preserves the local complete-state prefix after its original charge. -/
theorem install_kernel_state_prefix (key : CtxKey) (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    PrefixInv key ctx (replaceRecord (installServerKernel keyId binding kernel before.1.1.server.world.world).2 before) := by
  have charged := charge_state_prefix .administrative key before ctx held
  simpa only [PrefixInv, StateCaches, NativeLocal, RecordLocal, replaceRecord, server_install_primitive] using charged

/-- The actual supported installation callback derives its post-prefix facts from its incoming local invariant alone. -/
theorem install_kernel_word_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (keyId : U64) (binding : PeerBinding) (kernel : Kernel)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Bool × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((installKernelWord keyId binding kernel).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [installKernelWord, world_work_run] at supported
  simp only [StateT.run, simulateQ_pure, map_pure, install_pure_apply, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact install_kernel_state_prefix key keyId binding kernel before ctx held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installKernelWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installKernelWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_state_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_state_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installKernelWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.installServerKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.chargeKind]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_server_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.install_kernel_state_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.charge_state_prefix]
