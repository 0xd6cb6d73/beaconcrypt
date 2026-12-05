-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsCacheFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInvariant
/-! Symbolic root coherence is monotone under exact cache extension and retains literal versus atom constructors. Replay and map stability use these symbolic keys before any root-byte interpretation. -/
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

/-- Growing the cache preserves every old literal or atom root's exact handle. -/
theorem known_keeps (hmac : PqxdhSecretInputKdf.HmacSha512) (before after : RootOracleH.QueryCache)
    (key : Key) (handle : Handle) (known : KnownH hmac before key handle) (extended : Extends before after) :
    KnownH hmac after key handle := by
  cases word : key.word with
  | literal value => simpa only [KnownH, word] using known
  | atom =>
      simpa only [KnownH, word] using extended _ _ (by simpa only [KnownH, word] using known)

/-- Every actual key-root result is coherent with that same key in its returned cache. -/
theorem root_known (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) (key : Key)
    (before : RootCacheH) (result : Handle × RootCacheH)
    (supported : result ∈ support ((root hmac index key).run before)) :
    KnownH hmac result.2.1 key result.1 := by
  cases word : key.word with
  | literal value =>
      simp only [root, word, StateT.run_pure, mem_support_pure_iff] at supported
      simp only [supported, KnownH, word]
  | atom =>
      simpa only [KnownH, word] using rootH_binding index
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key)
        before result (by simpa only [root, word] using supported)

/-- Every actual key-root query preserves all preceding cache bindings. -/
theorem root_cache (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) (key : Key)
    (before : RootCacheH) (result : Handle × RootCacheH)
    (supported : result ∈ support ((root hmac index key).run before)) :
    Extends before.1 result.2.1 := by
  cases word : key.word with
  | literal value =>
      simp only [root, word, StateT.run_pure, mem_support_pure_iff] at supported
      simpa only [supported] using extends_refl before.1
  | atom =>
      exact rootH_extends index
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key)
        before result (by simpa only [root, word] using supported)

/-- A coherent key replays the identical handle, cache and fresh count without another draw. -/
theorem known_reply (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) (key : Key)
    (before : RootCacheH) (handle : Handle) (known : KnownH hmac before.1 key handle) :
    (root hmac index key).run before = pure (handle, before) := by
  cases word : key.word with
  | literal value =>
      simp only [KnownH, word] at known
      simp only [root, word, StateT.run_pure, known]
  | atom =>
      simpa only [root, word] using rootH_cached index
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key)
        before handle (by simpa only [KnownH, word] using known)

#guard_full_output_values known_reply includes [rootH_cached]
#guard_full_output_values root_known includes [rootH_binding]
#guard_full_output_values root_cache includes [rootH_extends]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_reply
