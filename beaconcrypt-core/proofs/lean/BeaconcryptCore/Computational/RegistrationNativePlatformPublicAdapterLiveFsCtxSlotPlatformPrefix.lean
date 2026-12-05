-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotLenses

/-! Every actual platform allocation/helper/writer callback preserves the initialized source prefix while retaining its complete reached P and original probabilistic result. Platform coins do not charge World counters or alter selected/known histories, old receipt cuts, provider or root cache. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem platform_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Rejoin only the actual returned platform coordinate over the supplied reached complete Word state, without a mask or query. -/
def commitPlatform {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (after : P) (reached : State n source P KemSK) : State n source P KemSK :=
  (({reached.1.1 with platform := after}, reached.1.2), reached.2)

/-- Platform rejoin retains current/historical cache domains, all counter/marker locality and the complete CTX invariant. -/
theorem commit_platform_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (after : P) (reached : State n source P KemSK) (held : PrefixInv key ctx reached) :
    PrefixInv key ctx (commitPlatform after reached) := held

/-- The exact source projection commits returned P over the same reached Native and retains provider, every old receipt and root cache. -/
theorem commit_platform_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (after : P) (reached : State n source P KemSK) :
    projectState key cache (commitPlatform after reached) =
      (({(projectState key cache reached).1.1 with platform := after},
        (projectState key cache reached).1.2), (projectState key cache reached).2) := rfl

/-- Any supported actual platform callback retains all prefix facts and its actual complete P result, with no postcondition premise. -/
theorem platform_work_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT P ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((platformWork work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [platformWork, nativeWork, StateT.run, simulateQ_map, evaluate_ctx,
    Functor.map_map] at supported
  rw [platform_map_apply] at supported
  have coins := Known.coin_program_source real decode crypto key (work before.1.1.platform) ctx
  dsimp only [StateT.run] at coins
  rw [coins] at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commitPlatform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commitPlatform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platform_work_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.evaluate_ctx]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commitPlatform excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative]
