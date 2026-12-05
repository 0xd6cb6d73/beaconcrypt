-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordRootCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo
/-! Local selected-root cache laws retain actual handle constructors and all old bindings. They use symbolic family coordinates before interpretation, including repeated messages and literal roots with equal bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Key)
open PqxdhCorrelatedExtractFamily (Message)

/-- Cache extension preserves exact opaque handles, including their root/known constructor. -/
def Extends (before after : RootOracleH.QueryCache) : Prop :=
  ∀ message handle, before message = some handle → after message = some handle

/-- Literal keys compute their original deterministic known root; atom keys use the selected-ordinal opaque memo. -/
noncomputable def root (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (key : Key) : StateT RootCacheH (OracleComp CellSpec) Handle :=
  match key.word with
  | .literal value => pure (.known (RawCtxFreshChainCut.concreteChain
      (PqxdhSecretInputKdf.expandRoot hmac (PqxdhSecretInputKdf.extract hmac (key.head.toList ++ value.toList)))))
  | .atom => rootH index (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key)

/-- A cached family coordinate returns its identical handle and full unchanged cache/count, with no draw. -/
theorem rootH_cached (index : Nat) (message : Message) (before : RootCacheH) (handle : Handle)
    (cached : before.1 message = some handle) :
    (rootH index message).run before = pure (handle, before) := by
  simp only [rootH, StateT.run, StateT.mk, cached]

/-- A fresh family coordinate follows exactly the selected pure root branch or original uniform miss branch. -/
theorem rootH_missing (index : Nat) (message : Message) (before : RootCacheH)
    (missing : before.1 message = none) :
    (rootH index message).run before =
      (if before.2 = index then pure (.root, (before.1.cacheQuery message .root, before.2 + 1))
      else do
        let sampled ← simulateQ coins ($ᵗ PqxdhSecretInputKdf.RootOutput)
        let handle := Handle.known (RawCtxFreshChainCut.concreteChain sampled)
        pure (handle, (before.1.cacheQuery message handle, before.2 + 1))) := by
  simp only [rootH, StateT.run, StateT.mk, missing]

/-- Leaving a cache unchanged preserves every exact handle binding. -/
theorem extends_refl (cache : RootOracleH.QueryCache) : Extends cache cache :=
  fun _ _ found => found

#guard_full_output_values root includes [rootH]
#guard_full_output_values root excludes [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.Extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.Extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_cached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_cached

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_missing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.extends_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.extends_refl
