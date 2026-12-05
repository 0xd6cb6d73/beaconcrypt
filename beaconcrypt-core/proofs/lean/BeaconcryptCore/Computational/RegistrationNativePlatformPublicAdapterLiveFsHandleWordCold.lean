-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInvariant
/-! Cold opaque state is constructed by copying the actual source fields and representing every existing kernel as a known chain. The constructor's empty token table, proved separately from its supported source branch, makes the private default root map unobservable. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
section Cold
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- All actual source logs, counters, caches, metadata and World fields are copied; only live kernels receive their known-chain representation. -/
def coldEnvironmentH (before : RegistrationServerRootCompiler.Local n) : EnvironmentH n :=
  ⟨before.auxiliary, before.requests, before.recordRequests,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld knownKernel before.world.1,
    before.world.2⟩

/-- The cold reference store has no live tokens; actual constructor support will supply that source fact internally. -/
def coldNativeH (before : RegistrationNativeKemServerState.State n source × P) : NativeH n source P :=
  ⟨⟨before.1.server.control, before.1.server.pin, before.1.server.consumed, [], coldEnvironmentH before.1.server.world⟩,
    before.1.beacons, before.1.parsedAccepts,
    fun _ => .known (RawCtxFreshChainCut.concreteChain (List.Vector.replicate 32 0)), before.2⟩

/-- The original private KEM provider, root trace and root cache all start empty, independently of the selected root. -/
def cold (before : RegistrationNativeKemServerState.State n source × P) : StateH n source P KemSK :=
  ((coldNativeH before, ((RegistrationNativeSecretWordKemPool.empty, none), [])), (∅, 0))

/-- Known-chain representation restores the complete original environment for every selected root. -/
theorem render_coldEnvironmentH (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : RegistrationServerRootCompiler.Local n) :
    renderEnvironment crypto root (coldEnvironmentH before) = before := by
  cases before with
  | mk auxiliary requests recordRequests world =>
      rcases world with ⟨world, signing⟩
      dsimp only [renderEnvironment, coldEnvironmentH]
      rw [RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.world_roundtrip
        knownKernel (renderKernel crypto root) (render_knownKernel crypto root)]

/-- This local representation lemma uses only an empty token table; the initialized endpoint derives that fact from the actual constructor. -/
theorem render_coldNativeH (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : RegistrationNativeKemServerState.State n source × P) (empty : before.1.server.sessions = []) :
    renderNative crypto root (coldNativeH before) = before := by
  rcases before with ⟨⟨server, beacons, parsed⟩, platform⟩
  cases server with
  | mk control pin consumed sessions world =>
      dsimp only at empty
      subst sessions
      simp only [renderNative, coldNativeH,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore,
        List.map_nil, render_coldEnvironmentH]

/-- Cold state satisfies the world-free cache/reference invariant by its actual empty live and receipt tables. -/
theorem cold_inv (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : RegistrationNativeKemServerState.State n source × P) :
    InvW hmac (cold (KemSK := KemSK) before) := by
  constructor
  · intro message handle found
    simp only [cold, QueryCache.empty_apply, reduceCtorEq] at found
  · intro entry member
    simp only [cold, coldNativeH, List.not_mem_nil] at member
  · intro entry member
    simp only [cold, List.not_mem_nil] at member
  · intro entry member
    simp only [cold, List.not_mem_nil] at member

/-- Cold projection preserves the literal original byte Word initialization and empty pinned-root cache. -/
theorem proj_cold (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : RegistrationNativeKemServerState.State n source × P) (empty : before.1.server.sessions = []) :
    projW crypto root (cold (KemSK := KemSK) before) =
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold before, (∅, 0)) := by
  simp only [projW, cold, renderWord, render_coldNativeH crypto root before empty, List.map_nil,
    projectRootCache, projectRootTable]
  rfl

end Cold
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldEnvironmentH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldEnvironmentH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_coldEnvironmentH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_coldEnvironmentH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_coldNativeH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_coldNativeH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.proj_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.proj_cold
