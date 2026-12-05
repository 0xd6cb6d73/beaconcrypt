-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsLeafStage
/-! The actual root leaf preserves current and saved root-reference coherence, root constructor discipline, and successful receipt admission. Saved receipts use their own frozen native maps. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- An admitted result keeps every invariant field, including the old map of the newly saved pre-call snapshot. -/
theorem leafResult_admitted_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Handle × RootCacheH) (prior : InvW hmac before)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request)
    (supported : result ∈ support ((root hmac index (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)).run before.2)) :
    InvW hmac (leafResult request word before (some result.1, result.2)).2 := by
  refine ⟨root_kinds hmac index _ before.2 result prior.cacheKinds supported,
    live_updated hmac index _ before.2 before.1.1 result prior.live supported, ?_, ?_⟩
  · simp only [leafResult, show RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request from admitted.2, ite_true, List.mem_append, List.mem_singleton]
    exact fun entry member => member.elim
      (fun old => live_keeps hmac before.2.1 result.2.1 entry.before.1 (prior.saved entry old)
        (root_cache hmac index _ before.2 result supported))
      (fun same => same.symm ▸ live_keeps hmac before.2.1 result.2.1 before.1.1 prior.live
        (root_cache hmac index _ before.2 result supported))
  · simp only [leafResult, show RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request from admitted.2, ite_true, List.mem_append, List.mem_singleton]
    rintro entry (old | rfl) handle reply
    · exact ⟨(prior.replies entry old handle reply).1,
        known_keeps hmac before.2.1 result.2.1 _ handle (prior.replies entry old handle reply).2
          (root_cache hmac index _ before.2 result supported)⟩
    · exact ⟨admitted, (Option.some.inj reply) ▸ root_known hmac index _ before.2 result supported⟩

/-- A none result leaves live state and cache fixed while any new receipt has no successful reply. -/
theorem leafResult_none_inv (hmac : PqxdhSecretInputKdf.HmacSha512)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (prior : InvW hmac before) : InvW hmac (leafResult request word before (none, before.2)).2 := by
  refine ⟨prior.cacheKinds, prior.live, ?_, ?_⟩
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
    · simp only [leafResult, fixed, ite_true, List.mem_append, List.mem_singleton]
      exact fun entry member => member.elim (prior.saved entry) (fun same => same.symm ▸ prior.live)
    · simpa only [leafResult, fixed, ite_false] using prior.saved
  · by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
    · simp only [leafResult, fixed, ite_true, List.mem_append, List.mem_singleton]
      rintro entry (old | rfl) handle reply
      · exact prior.replies entry old handle reply
      · cases reply
    · simpa only [leafResult, fixed, ite_false] using prior.replies

/-- Every supported actual root leaf preserves the entire world-free reference invariant. -/
theorem leaf_inv (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK) (prior : InvW hmac before)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) : InvW hmac result.2 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨sampled, sampledSupport, rfl⟩ := supported
    exact leafResult_admitted_inv hmac index request word before sampled prior admitted sampledSupport
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    exact supported.symm ▸ leafResult_none_inv hmac request word before prior

/-- Interpreting the actual leaf's cells preserves the same full supported-result invariant. -/
theorem leaf_inv_simulated (impl : QueryImpl CellSpec ProbComp)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK) (prior : InvW hmac before)
    (supported : result ∈ support (simulateQ impl ((rootLeafH hmac index request word).run before))) :
    InvW hmac result.2 :=
  leaf_inv hmac index request word before result prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leafResult_admitted_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leafResult_admitted_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leafResult_none_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leafResult_none_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_inv_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_inv_simulated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_updated, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_keeps, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_keeps]
