-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsMap
/-! The actual root handler preserves the constructor discipline of the private root cache. The selected root and concrete known roots are the only constructors introduced by a fresh coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhCorrelatedExtractFamily (Message)

/-- Inserting a root constructor preserves the constructor discipline at every coordinate. -/
theorem cacheQuery_kinds (before : RootOracleH.QueryCache) (message : Message) (handle : Handle)
    (kinds : ∀ other previous, before other = some previous → rootReferenceKind previous)
    (kind : rootReferenceKind handle) :
    ∀ other current, before.cacheQuery message handle other = some current → rootReferenceKind current :=
  fun other current found =>
    if same : other = message then
      (Option.some.inj ((QueryCache.cacheQuery_self before message handle).symm.trans (same ▸ found))) ▸ kind
    else kinds other current ((QueryCache.cacheQuery_of_ne before handle same).symm.trans found)

/-- Every actual atom-root transition preserves all cached root constructors. -/
theorem rootMove_kinds {index : Nat} {message : Message} {before : RootCacheH}
    {result : Handle × RootCacheH}
    (kinds : ∀ other handle, before.1 other = some handle → rootReferenceKind handle)
    (move : RootMove index message before result) :
    ∀ other handle, result.2.1 other = some handle → rootReferenceKind handle :=
  match move with
  | .cached _ _ => kinds
  | .selected _ _ => cacheQuery_kinds _ _ _ kinds True.intro
  | .uniform _ _ _ => cacheQuery_kinds _ _ _ kinds True.intro

/-- The free atom-root handler cannot add a lineage handle to the root cache. -/
theorem rootH_kinds (index : Nat) (message : Message) (before : RootCacheH)
    (result : Handle × RootCacheH)
    (kinds : ∀ other handle, before.1 other = some handle → rootReferenceKind handle)
    (supported : result ∈ support ((rootH index message).run before)) :
    ∀ other handle, result.2.1 other = some handle → rootReferenceKind handle :=
  rootMove_kinds kinds (rootH_move index message before result supported)

/-- Literal roots leave the cache fixed and atom roots preserve its constructor discipline. -/
theorem root_kinds (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (key : RegistrationNativeSecretWord.Key) (before : RootCacheH) (result : Handle × RootCacheH)
    (kinds : ∀ other handle, before.1 other = some handle → rootReferenceKind handle)
    (supported : result ∈ support ((root hmac index key).run before)) :
    ∀ other handle, result.2.1 other = some handle → rootReferenceKind handle := by
  cases word : key.word with
  | literal value =>
      simp only [root, word, StateT.run_pure, mem_support_pure_iff] at supported
      simpa only [supported] using kinds
  | atom => exact rootH_kinds index _ before result kinds (by simpa only [root, word] using supported)

/-- The handle returned for an actual key is a root constructor, including exact replay. -/
theorem root_kind (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (key : RegistrationNativeSecretWord.Key) (before : RootCacheH) (result : Handle × RootCacheH)
    (kinds : ∀ other handle, before.1 other = some handle → rootReferenceKind handle)
    (supported : result ∈ support ((root hmac index key).run before)) : rootReferenceKind result.1 :=
  KnownH_kind hmac result.2.1 (root_kinds hmac index key before result kinds supported)
    key result.1 (root_known hmac index key before result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.cacheQuery_kinds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.cacheQuery_kinds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootMove_kinds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootMove_kinds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_kinds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_kinds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_kinds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_kinds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_kind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_kind

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_kind includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootH_move, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.cacheQuery_kinds]
