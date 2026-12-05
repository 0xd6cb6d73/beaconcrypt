-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsKnown
/-! A new actual root result preserves every previously coherent symbolic key in the private reference map. Equal keys use exact replay; different keys use the literal one-key update law. No root-byte separation is required. -/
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

/-- The private map cannot change the meaning of an earlier coherent reference, including when this query repeats it. -/
theorem roots_stable (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (roots : Key → Handle) (key previous : Key) (before : RootCacheH) (result : Handle × RootCacheH)
    (known : KnownH hmac before.1 previous (roots previous))
    (supported : result ∈ support ((root hmac index key).run before)) :
    Function.update roots key result.1 previous = roots previous := by
  by_cases same : previous = key
  · subst previous
    rw [known_reply hmac index key before (roots key) known, mem_support_pure_iff] at supported
    simp only [supported, Function.update_self]
  · exact Function.update_of_ne same result.1 roots

/-- Updating the current queried key preserves coherence of every earlier referenced key in the grown cache. -/
theorem updated_known (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (roots : Key → Handle) (key previous : Key) (before : RootCacheH) (result : Handle × RootCacheH)
    (known : KnownH hmac before.1 previous (roots previous))
    (supported : result ∈ support ((root hmac index key).run before)) :
    KnownH hmac result.2.1 previous (Function.update roots key result.1 previous) := by
  rw [roots_stable hmac index roots key previous before result known supported]
  exact known_keeps hmac before.1 result.2.1 previous (roots previous) known
    (root_cache hmac index key before result supported)

/-- The newly updated key is coherent with its actual returned handle. -/
theorem updated_current (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (roots : Key → Handle) (key : Key) (before : RootCacheH) (result : Handle × RootCacheH)
    (supported : result ∈ support ((root hmac index key).run before)) :
    KnownH hmac result.2.1 key (Function.update roots key result.1 key) := by
  simpa only [Function.update_self] using root_known hmac index key before result supported

/-- Cache growth preserves coherence of each retained token in an immutable Native snapshot. -/
theorem live_keeps {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512) (before after : RootOracleH.QueryCache)
    (native : NativeH n source P) (prior : LiveKnownH hmac before native) (extended : Extends before after) :
    LiveKnownH hmac after native :=
  fun entry member ready same => known_keeps hmac before after ready.reference (native.roots ready.reference)
    (prior entry member ready same) extended

/-- Recording an actual root result preserves every currently retained token in the updated private map. -/
theorem live_updated {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) (key : Key) (before : RootCacheH)
    (native : NativeH n source P) (result : Handle × RootCacheH) (prior : LiveKnownH hmac before.1 native)
    (supported : result ∈ support ((root hmac index key).run before)) :
    LiveKnownH hmac result.2.1 { native with roots := Function.update native.roots key result.1 } :=
  fun entry member ready same => updated_known hmac index native.roots key ready.reference before result
    (prior entry member ready same) supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_stable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.updated_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.updated_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.updated_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.updated_current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_updated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_updated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_stable includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_reply]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_updated includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.updated_known]
