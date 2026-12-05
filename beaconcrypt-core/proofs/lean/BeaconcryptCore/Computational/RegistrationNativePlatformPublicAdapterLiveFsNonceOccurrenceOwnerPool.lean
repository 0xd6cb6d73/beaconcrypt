-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceProviderWords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentCreateMarkers

/-! Fresh provider ordinals remain unique in stored owners. Phase changes retain the actual handle. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeBeaconFrontend
variable {source : RegistrationNativeMldsa.Source}

/-- Stored owner handles are distinct and already allocated in the real provider pool. -/
def OwnerHandles (owners : RegistrationNativeBeaconFrontend.State source) (poolLength : Nat) : Prop :=
  (owners.map Owner.kemHandle).Nodup ∧ ∀ handle ∈ owners.map Owner.kemHandle, handle < poolLength

/-- The empty original owner list has no handle or allocation obligation. -/
theorem owner_handles_empty (poolLength : Nat) : OwnerHandles ([] : RegistrationNativeBeaconFrontend.State source) poolLength := by
  simp [OwnerHandles]

/-- Existing owners retain their property when the append-only provider pool grows. -/
theorem owner_handles_mono (owners : RegistrationNativeBeaconFrontend.State source) (old new : Nat)
    (held : OwnerHandles owners old) (grows : old ≤ new) : OwnerHandles owners new :=
  ⟨held.1, fun handle member => Nat.lt_of_lt_of_le (held.2 handle member) grows⟩

/-- Appending the actual fresh ordinal preserves uniqueness, even if all public-key bytes alias. -/
theorem owner_handles_append (owners : RegistrationNativeBeaconFrontend.State source) (poolLength : Nat)
    (held : OwnerHandles owners poolLength) (fresh : Owner source) (allocated : fresh.kemHandle = poolLength) :
    OwnerHandles (owners ++ [fresh]) (poolLength + 1) := by
  constructor
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons,
      List.mem_nil_iff, not_false_eq_true, List.nodup_nil, and_self]
    refine ⟨held.1, trivial, ?_⟩
    intro handle member other singleton
    simp only [List.mem_cons, List.not_mem_nil, or_false] at singleton
    subst other
    have bound := held.2 handle member
    rw [allocated]
    omega
  · intro handle member
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with member | rfl
    · exact Nat.lt_trans (held.2 handle member) (Nat.lt_succ_self poolLength)
    · omega

/-- Replacing a stored owner with the same handle retains the complete ordered handle list. -/
theorem owner_handles_map_set (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat)
    (current replacement : Owner source) (found : owners[index]? = some current)
    (same : replacement.kemHandle = current.kemHandle) :
    (owners.set index replacement).map Owner.kemHandle = owners.map Owner.kemHandle := by
  induction owners generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst current
      simp [same]
    | succ index =>
      simp only [List.getElem?_cons_succ] at found
      simpa using congrArg (List.cons head.kemHandle) (ih index found)

/-- Any actual phase/history replacement preserving its handle keeps the allocation invariant. -/
theorem owner_handles_replace (owners : RegistrationNativeBeaconFrontend.State source) (poolLength index : Nat)
    (held : OwnerHandles owners poolLength) (current replacement : Owner source)
    (found : owners[index]? = some current) (same : replacement.kemHandle = current.kemHandle) :
    OwnerHandles (owners.set index replacement) poolLength := by
  unfold OwnerHandles
  rw [owner_handles_map_set owners index current replacement found same]
  exact held

/-- The original birth constructor stores the returned pool ordinal literally. -/
theorem birth_handle {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pin : session.ServerAuthenticationPin) (identity : PqxdhJointIdentity.IdentitySeed)
    (prekey : PqxdhJointGapDh.ScalarBytes) (born : Nat × PqxdhKemIndCca.MlKem768PublicKey) (worldOwner : Nat) :
    (RegistrationNativeBeaconBirth.owner setup source pin identity prekey born worldOwner).kemHandle = born.1 := rfl

/-- The original phase replacement changes no owner handle, whether its index exists or not. -/
theorem owner_handles_phase (owners : RegistrationNativeBeaconFrontend.State source) (poolLength index : Nat)
    (held : OwnerHandles owners poolLength) (phase : Phase) :
    OwnerHandles (match owners[index]? with
      | none => owners
      | some current => owners.set index { current with phase }) poolLength := by
  cases found : owners[index]? with
  | none => exact held
  | some current => exact owner_handles_replace owners poolLength index held current _ found rfl

/-- The actual signing-history update likewise preserves the ordered handles and range. -/
theorem owner_handles_log (owners : RegistrationNativeBeaconFrontend.State source) (poolLength index : Nat)
    (held : OwnerHandles owners poolLength) (message : Pqxdh.Bytes)
    (signature : PqxdhEd25519EufCma.Ed25519Signature) :
    OwnerHandles (match owners[index]? with
      | none => owners
      | some current => owners.set index { current with edHistory := current.edHistory ++ [.signed message signature] }) poolLength := by
  cases found : owners[index]? with
  | none => exact held
  | some current => exact owner_handles_replace owners poolLength index held current _ found rfl

open PqxdhKemIndCca
open RegistrationNativeSecretWordKemInterface (WordPoolSpec Routed)
open RegistrationNativeSecretWordKemProvider (pool ordinary)
open RegistrationNativeSecretWordKemEarly (early)
variable {I KemSK : Type} {base : OracleSpec I}

/-- All actual indexed-pool queries retain the old key list as a prefix; only create can append. -/
theorem pool_keys_prefix (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (phase : Option MlKem768Ciphertext)
    (query : (WordPoolSpec KemSK).Domain) (before : RegistrationNativeSecretWordKemPool.Pool KemSK)
    (result : (WordPoolSpec KemSK).Range query × RegistrationNativeSecretWordKemPool.Pool KemSK)
    (supported : result ∈ support ((pool baseImpl kem selected pairs phase query).run before)) :
    ∃ extra, result.2.keys = before.keys ++ extra := by
  cases query with
  | create =>
    obtain ⟨pair, _, _, appended⟩ := pool_create_fresh baseImpl kem selected pairs phase before result supported
    exact ⟨[pair], appended⟩
  | reveal handle =>
    simp only [pool, StateT.run, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨[], by simp [RegistrationNativeSecretWordKemPool.record]⟩
  | decapsulate handle ciphertext =>
    simp only [pool, StateT.run] at supported
    cases found : before.keys[handle]? with
    | none =>
      simp only [found, pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨[], by simp [RegistrationNativeSecretWordKemPool.record]⟩
    | some pair =>
      by_cases selectedHere : handle = selected ∧ phase = some ciphertext
      · simp only [found] at supported
        rw [ite_eq_left selectedHere] at supported
        simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨[], by simp [RegistrationNativeSecretWordKemPool.record]⟩
      · simp only [found, selectedHere, ite_false, mem_support_bind_iff] at supported
        obtain ⟨answer, _, supported⟩ := supported
        simp only [support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨[], by simp [RegistrationNativeSecretWordKemPool.record]⟩

/-- Ordinary provider queries preserve every old pool key, including after reveal or decapsulation. -/
theorem ordinary_keys_prefix (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (phase : Option MlKem768Ciphertext)
    (query : (Routed KemSK).Domain) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (Routed KemSK).Range query × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((ordinary baseImpl kem selected pairs phase query).run before)) :
    ∃ extra, result.2.1.keys = before.1.keys ++ extra := by
  rcases query with (query | query) | query | key
  · cases query <;> simp only [ordinary, StateT.run, support_map] at supported <;>
      obtain ⟨original, _, rfl⟩ := supported <;> exact ⟨[], by simp⟩
  · simp only [ordinary, StateT.run, support_map] at supported
    obtain ⟨original, _, rfl⟩ := supported
    exact ⟨[], by simp⟩
  · simp only [ordinary, StateT.run, support_map] at supported
    obtain ⟨original, originalSupported, rfl⟩ := supported
    exact pool_keys_prefix baseImpl kem selected pairs phase query before.1 original originalSupported
  · simp only [ordinary, StateT.run, support_map] at supported
    obtain ⟨original, _, rfl⟩ := supported
    exact ⟨[], by simp⟩

/-- The early exposed branch changes only its marker, so the complete provider remains append-only. -/
theorem early_keys_prefix (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (query : (Routed KemSK).Domain)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (Routed KemSK).Range query × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((early baseImpl kem selected pairs publicKey challenge query).run before)) :
    ∃ extra, result.2.1.keys = before.1.keys ++ extra := by
  rcases query with (query | query) | query | key
  · cases query <;>
      exact ordinary_keys_prefix baseImpl kem selected pairs (some challenge) _ before result supported
  · exact ordinary_keys_prefix baseImpl kem selected pairs (some challenge) _ before result supported
  · exact ordinary_keys_prefix baseImpl kem selected pairs (some challenge) _ before result supported
  · cases phase : before.2 with
    | some marker =>
      simp only [early, StateT.run, phase] at supported
      exact ordinary_keys_prefix baseImpl kem selected pairs (some challenge) _ before result supported
    | none =>
      simp only [early, StateT.run, phase, mem_support_bind_iff] at supported
      obtain ⟨sampled, _, supported⟩ := supported
      by_cases matching : key = publicKey
      · simp only [matching, ite_true, pure_bind, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨[], by simp⟩
      · simp only [matching, ite_false, mem_support_bind_iff] at supported
        obtain ⟨reply, _, supported⟩ := supported
        simp only [support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨[], by simp⟩

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {P : Type}

private theorem component_early_keys (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (query : (Routed KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : (Routed KemSK).Range query × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      (Component.provider (early setup.baseImpl setup.kem selected pairs publicKey challenge query) before)) :
    ∃ extra, result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ extra := by
  obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
  exact early_keys_prefix setup.baseImpl setup.kem selected pairs publicKey challenge query
    before.1.2.1 original originalSupported

/-- Every concrete routed callback retains all earlier actual pool entries as a prefix. -/
theorem component_keys_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (query : (Routed KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : (Routed KemSK).Range query × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      (Component.routedKem setup selected pairs publicKey challenge exposed query before)) :
    ∃ extra, result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ extra := by
  rcases query with (query | query) | query | key
  · cases query <;> exact component_early_keys setup selected pairs publicKey challenge _ before result supported
  · exact component_early_keys setup selected pairs publicKey challenge _ before result supported
  · exact component_early_keys setup selected pairs publicKey challenge _ before result supported
  · cases exposed with
    | true => exact component_early_keys setup selected pairs publicKey challenge _ before result supported
    | false =>
      change result ∈ support
        (Component.provider (StateT.lift (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
          simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))) before) at supported
      obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
      simp only [StateT.run_lift, mem_support_bind_iff] at originalSupported
      obtain ⟨reply, _, originalSupported⟩ := originalSupported
      simp only [support_pure, Set.mem_singleton_iff] at originalSupported
      subst original
      exact ⟨[], by simp⟩

/-- Actual provider calls cannot invalidate the allocated range of an existing stored owner list. -/
theorem component_owner_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (query : (Routed KemSK).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (held : OwnerHandles owners before.1.2.1.1.keys.length)
    (result : (Routed KemSK).Range query × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      (Component.routedKem setup selected pairs publicKey challenge exposed query before)) :
    OwnerHandles owners result.2.1.2.1.1.keys.length := by
  obtain ⟨extra, appended⟩ := component_keys_prefix setup selected pairs publicKey challenge exposed query before result supported
  apply owner_handles_mono owners before.1.2.1.1.keys.length _ held
  rw [appended, List.length_append]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnerHandles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnerHandles
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_mono
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_append
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_replace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_replace
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_handle
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_phase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_log
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_keys_prefix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_keys_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_keys_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_keys_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OwnerHandles excludes [
  simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_replace includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_map_set]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_phase includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_replace]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_keys_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_create_fresh]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_keys_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_keys_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_keys_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_mono]
