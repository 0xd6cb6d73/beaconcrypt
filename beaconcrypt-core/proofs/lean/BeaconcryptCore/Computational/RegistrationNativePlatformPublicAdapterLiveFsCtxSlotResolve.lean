-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotWorldCoins

/-! Legacy references keep the actual seed-table sampler, existing used-slot policy and all counted World state. Their concrete materials remain known slots, including aliases. This route does not replace directional selected cell steps or add a root/key draw. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem resolve_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- The original used-slot policy is unchanged for known and legacy hidden references. -/
def unused {n : Nat} (before : RecordState n) (role : Role) : KernelRef n → Bool
  | .known _ => true
  | .hidden slot => !(before.used slot role)

/-- The exact original used marker changes only the selected legacy slot and role. -/
def markUsed {n : Nat} (before : RecordState n) (role : Role) : KernelRef n → RecordState n
  | .known _ => before
  | .hidden slot => { before with used := Function.update before.used slot (Function.update (before.used slot) role true) }

/-- A legacy seed reference executes the original counted table sampler and embeds its whole kernel as known material. -/
noncomputable def resolve {n : Nat} (role : Role) : KernelRef n →
    StateT (RecordState n) (OracleComp ServiceSpec) Kernel
  | .known current => pure (fromKernel (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.knownKernel current))
  | .hidden slot => fun before => do
      let result ← (sampled ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds)).run before
      pure (fromKernel (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.knownKernel
        (PqxdhRecordLiftWorld.kernel role result.1.1)), { result.2 with seeds := result.1.2 })

/-- Kernel representation does not change the actual used-slot eligibility test. -/
theorem unused_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RecordState n) (role : Role) (ref : KernelRef n) :
    unused before role ref = RegistrationNativePlatformPublicAdapterLiveFsHandleWord.unusedH (projectRecord key cache before) role ref := by
  cases ref <;> rfl

/-- Every exact used-marker update retains the entire original projected World. -/
theorem mark_used_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RecordState n) (role : Role) (ref : KernelRef n) :
    projectRecord key cache (markUsed before role ref) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.markUsedH (projectRecord key cache before) role ref := by
  cases ref <;> rfl

/-- Actual resolution preserves the complete original kernel, World and all CTX state with the same seed sampler. -/
theorem resolve_source {n : Nat}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (role : Role) (ref : KernelRef n) (before : RecordState n)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((projectKernel key result.1.1, projectRecord key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((resolve role ref).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH role ref).run
          (projectRecord key ctx.2.cache before)) := by
  cases ref with
  | known current =>
      simp only [resolve, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH,
        StateT.run_pure, simulateQ_pure, map_pure, kernel_roundtrip]
  | hidden slot =>
      have draws := sampled_source real decode ctxCrypto key crypto world stop direction ordinal
        ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds) before ctx
      have mapped := congrArg (fun work => (fun result =>
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.knownKernel (PqxdhRecordLiftWorld.kernel role result.1.1.1),
          { result.1.2 with seeds := result.1.1.2 }), result.2)) <$> work) draws
      simpa only [resolve, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.resolveH,
        StateT.run, bind_pure_comp, simulateQ_map, resolve_state_map_apply, Functor.map_map,
        kernel_roundtrip, projectRecord] using mapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.unused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.unused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.markUsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.markUsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.unused_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.unused_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mark_used_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.mark_used_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.resolve excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectRecord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
