-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsLeafOutcome
/-! Literal replay-aware retention and one-use consumption preserve coherent root references. Updating an actual queried root also preserves the full native restoration of earlier live tokens, without requiring distinct root values. -/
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

/-- Every live one-use storage entry uses a coherent root from the private reference map. -/
noncomputable def StoredKnown {World : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (cache : RootOracleH.QueryCache) (roots : Key → Handle)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World) : Prop :=
  ∀ ready, some ready ∈ store.sessions → KnownH hmac cache ready.reference (roots ready.reference)

/-- The native invariant and the storage predicate quantify precisely the same retained references. -/
theorem live_stored (hmac : PqxdhSecretInputKdf.HmacSha512) (cache : RootOracleH.QueryCache)
    (native : NativeH n source P) :
    LiveKnownH hmac cache native ↔ StoredKnown hmac cache native.roots native.server :=
  ⟨fun prior ready member => prior (some ready) member ready rfl,
    fun prior _entry member ready same => prior ready (same ▸ member)⟩

/-- Literal replay-aware retention preserves old tokens and adds only the coherent reached completion. -/
theorem retain_known {World : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (cache : RootOracleH.QueryCache) (roots : Key → Handle)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (result : RustM (Option Nat × RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World))
    (prior : StoredKnown hmac cache roots before)
    (known : KnownH hmac cache ready.reference (roots ready.reference))
    (retained : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready before = result) :
    match result with | .ok (_, after) => StoredKnown hmac cache roots after | _ => True := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain at retained
  split at retained
  · cases retained; trivial
  · cases retained; trivial
  · cases retained; exact prior
  · cases retained
    exact fun previous present => (List.mem_append.mp present).elim (prior previous)
      (fun fresh => (Option.some.inj (List.mem_singleton.mp fresh)).symm ▸ known)

/-- Taking a literal one-use handle returns a coherent token and leaves every remaining token coherent. -/
theorem take_known {World : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (cache : RootOracleH.QueryCache) (roots : Key → Handle) (handle : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : StoredKnown hmac cache roots before) :
    StoredKnown hmac cache roots (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2 ∧
      ∀ ready, (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).1 = some ready →
        KnownH hmac cache ready.reference (roots ready.reference) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take
  split
  · exact ⟨prior, fun _ impossible => nomatch impossible⟩
  · exact ⟨prior, fun _ impossible => nomatch impossible⟩
  · rename_i ready found
    exact ⟨fun previous member => (List.mem_or_eq_of_mem_set member).elim (prior previous)
        (fun impossible => nomatch impossible),
      fun previous same => (Option.some.inj same) ▸ prior ready (List.mem_of_getElem? found)⟩

/-- Updating a queried root preserves the full native restoration of every previously live token. -/
theorem restore_root {World : Type} (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (values : Handle → Array U8 32#usize) (render : World → RegistrationServerRootCompiler.Local n)
    (roots : Key → Handle) (key : Key) (cache : RootCacheH) (result : Handle × RootCacheH)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : StoredKnown hmac cache.1 roots before)
    (supported : result ∈ support ((root hmac index key).run cache)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore
        (values ∘ Function.update roots key result.1) render before =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore (values ∘ roots) render before := by
  have sessions : before.sessions.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token
      (values ∘ Function.update roots key result.1))) = before.sessions.map
      (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token (values ∘ roots))) := by
    apply List.map_congr_left
    intro entry member
    cases entry with
    | none => rfl
    | some ready =>
        simp only [Option.map_some, RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native, Function.comp_apply,
          roots_stable hmac index roots key ready.reference cache result (prior ready member) supported]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore, sessions]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.StoredKnown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.StoredKnown
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_stored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.live_stored

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.take_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.take_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.restore_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.restore_root

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.restore_root includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.roots_stable, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore]
