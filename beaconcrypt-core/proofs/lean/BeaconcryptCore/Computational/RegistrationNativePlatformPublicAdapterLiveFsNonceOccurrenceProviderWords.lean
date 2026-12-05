-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishPhases
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentProvider
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly

/-! Actual KEM word tags and persistent provider phase. Literal byte aliases stay literal, and the complete provider result is retained through the real Slot compiler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativeSecretWordKemInterface (Routed)
open RegistrationNativeSecretWordKemProvider (ordinary)
open RegistrationNativeSecretWordKemEarly (early)
variable {I KemSK : Type} {base : OracleSpec I}

private theorem simulated_support {ι κ A : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (impl : QueryImpl spec (OracleComp target)) (work : OracleComp spec A) (result : A)
    (supported : result ∈ support (simulateQ impl work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn generalizing result with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, supported⟩ := supported
    exact (mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query _ _, ih reply _ supported⟩

/-- Every ordinary provider query retains its entering phase, with the actual pool reply. -/
theorem ordinary_phase (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (challenge : Option MlKem768Ciphertext)
    (query : (Routed KemSK).Domain) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (Routed KemSK).Range query × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((ordinary baseImpl kem selected pairs challenge query).run before)) :
    result.2.2 = before.2 := by
  rcases query with (query | query) <;> cases query <;>
    simp only [ordinary, StateT.run, support_map] at supported <;>
    obtain ⟨original, _, rfl⟩ := supported <;> rfl

/-- Ordinary encapsulation returns a literal word even when its bytes equal a prior challenge. -/
theorem ordinary_encap_literal (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (challenge : Option MlKem768Ciphertext)
    (key : MlKem768PublicKey) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (MlKem768Ciphertext × Word) × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((ordinary baseImpl kem selected pairs challenge (.inr (.inr key))).run before)) :
    ∃ secret, result.1.2 = Word.literal secret := by
  simp only [ordinary, StateT.run, support_map] at supported
  obtain ⟨original, _, rfl⟩ := supported
  exact ⟨original.2, rfl⟩

/-- Once present, the early-provider phase is retained by every actual subsequent query. -/
theorem early_phase_persistent (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge marker : MlKem768Ciphertext) (query : (Routed KemSK).Domain)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK) (present : before.2 = some marker)
    (result : (Routed KemSK).Range query × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((early baseImpl kem selected pairs publicKey challenge query).run before)) :
    result.2.2 = some marker := by
  rcases query with (query | query) <;> cases query <;>
    simp only [early, StateT.run, present] at supported <;>
    exact (ordinary_phase baseImpl kem selected pairs (some challenge) _ before result supported).trans present

/-- An encapsulation atom can originate only from the first exposed matching-key request. -/
theorem early_encap_atom (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey key : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (MlKem768Ciphertext × Word) × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((early baseImpl kem selected pairs publicKey challenge (.inr (.inr key))).run before))
    (atom : result.1.2 = Word.atom) :
    before.2 = none ∧ key = publicKey ∧ result.2.2 = some challenge := by
  cases phase : before.2 with
  | none =>
    simp only [early, StateT.run, phase] at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨sampled, _, supported⟩ := supported
    by_cases same : key = publicKey
    · simp only [same, ite_true, pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, same, rfl⟩
    · simp only [same, ite_false] at supported
      rw [mem_support_bind_iff] at supported
      obtain ⟨reply, replySupported, supported⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at supported
      subst result
      simp only [support_map] at replySupported
      obtain ⟨original, _, rfl⟩ := replySupported
      cases atom
  | some marker =>
    simp only [early, StateT.run, phase] at supported
    obtain ⟨secret, literal⟩ := ordinary_encap_literal baseImpl kem selected pairs (some challenge) key before result supported
    rw [literal] at atom
    cases atom

/-- A selected decapsulation atom requires the selected pool handle and the exact challenge. -/
theorem pool_decaps_atom (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected handle : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (phase : Option MlKem768Ciphertext)
    (ciphertext : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemPool.Pool KemSK)
    (result : Option Word × RegistrationNativeSecretWordKemPool.Pool KemSK)
    (supported : result ∈ support
      ((RegistrationNativeSecretWordKemProvider.pool baseImpl kem selected pairs phase (.decapsulate handle ciphertext)).run before))
    (atom : result.1 = some Word.atom) :
    handle = selected ∧ phase = some ciphertext ∧ ∃ pair, before.keys[handle]? = some pair := by
  simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run] at supported
  cases found : before.keys[handle]? with
  | none =>
    simp only [found, pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    cases atom
  | some pair =>
    by_cases selectedHere : handle = selected ∧ phase = some ciphertext
    · exact ⟨selectedHere.1, selectedHere.2, pair, rfl⟩
    · simp only [found, selectedHere, ite_false] at supported
      rw [mem_support_bind_iff] at supported
      obtain ⟨reply, replySupported, supported⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at supported
      subst result
      simp only [support_map] at replySupported
      obtain ⟨original, _, rfl⟩ := replySupported
      cases original <;> cases atom

/-- Early decapsulation uses handle/challenge routing even before the first exposed encapsulation. -/
theorem early_decaps_atom (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected handle : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge ciphertext : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : Option Word × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support
      ((early baseImpl kem selected pairs publicKey challenge (.inr (.inl (.decapsulate handle ciphertext)))).run before))
    (atom : result.1 = some Word.atom) :
    handle = selected ∧ ciphertext = challenge ∧ ∃ pair, before.1.keys[handle]? = some pair := by
  simp only [early, ordinary, StateT.run, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  have origin := pool_decaps_atom baseImpl kem selected handle pairs (some challenge) ciphertext before.1 original originalSupported atom
  exact ⟨origin.1, (Option.some.inj origin.2.1).symm, origin.2.2⟩

/-- Pool creation allocates a new ordinal and appends the actual returned key pair, even for aliases. -/
theorem pool_create_fresh (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (phase : Option MlKem768Ciphertext)
    (before : RegistrationNativeSecretWordKemPool.Pool KemSK)
    (result : (Nat × MlKem768PublicKey) × RegistrationNativeSecretWordKemPool.Pool KemSK)
    (supported : result ∈ support
      ((RegistrationNativeSecretWordKemProvider.pool baseImpl kem selected pairs phase .create).run before)) :
    ∃ pair, result.1.1 = before.keys.length ∧ result.1.2 = pair.1 ∧ result.2.keys = before.keys ++ [pair] := by
  simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run] at supported
  cases found : pairs[before.keys.length]? with
  | none =>
    simp only [found, support_map] at supported
    obtain ⟨pair, _, rfl⟩ := supported
    exact ⟨pair, rfl, rfl, rfl⟩
  | some pair =>
    simp only [found, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨pair, rfl, rfl, rfl⟩

/-- The concrete Slot provider returns one supported original complete value/pool result. -/
theorem component_provider_supported {n : Nat} {source : RegistrationNativeMldsa.Source} {P A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider work before)) :
    ∃ original ∈ support (work.run before.1.2.1),
      result = (original.1, ((before.1.1, (original.2, before.1.2.2)), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.provider,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork, StateT.run, simulateQ_map,
    support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact ⟨original, simulated_support _ _ _ (simulated_support _ _ _ originalSupported), rfl⟩

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

/-- Concrete Slot creation returns the old pool length and appends one actual pair. -/
theorem component_create_fresh (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (before : State n source P KemSK)
    (result : (Nat × MlKem768PublicKey) × State n source P KemSK)
    (supported : result ∈ support
      (Component.routedKem setup selected pairs publicKey challenge exposed (.inr (.inl .create)) before)) :
    ∃ pair, result.1.1 = before.1.2.1.1.keys.length ∧ result.1.2 = pair.1 ∧
      result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ [pair] := by
  change result ∈ support
    (Component.provider (early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inl .create))) before) at supported
  obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
  simp only [early, ordinary, StateT.run, support_map] at originalSupported
  obtain ⟨created, createdSupported, rfl⟩ := originalSupported
  exact pool_create_fresh setup.baseImpl setup.kem selected pairs (some challenge) before.1.2.1.1 created createdSupported

/-- Concrete selected decapsulation retains the actual selected handle/challenge and original pool key. -/
theorem component_decaps_atom (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected handle : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge ciphertext : MlKem768Ciphertext) (exposed : Bool) (before : State n source P KemSK)
    (result : Option Word × State n source P KemSK)
    (supported : result ∈ support
      (Component.routedKem setup selected pairs publicKey challenge exposed
        (.inr (.inl (.decapsulate handle ciphertext))) before))
    (atom : result.1 = some Word.atom) :
    handle = selected ∧ ciphertext = challenge ∧ ∃ pair, before.1.2.1.1.keys[handle]? = some pair := by
  change result ∈ support
    (Component.provider (early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl (.decapsulate handle ciphertext)))) before) at supported
  obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
  exact early_decaps_atom setup.baseImpl setup.kem selected handle pairs publicKey challenge ciphertext
    before.1.2.1 original originalSupported atom

/-- A concrete encapsulation atom requires exposure and consumes the entering empty provider phase. -/
theorem component_encap_atom (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey key : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (before : State n source P KemSK)
    (result : (MlKem768Ciphertext × Word) × State n source P KemSK)
    (supported : result ∈ support
      (Component.routedKem setup selected pairs publicKey challenge exposed (.inr (.inr key)) before))
    (atom : result.1.2 = Word.atom) :
    exposed = true ∧ before.1.2.1.2 = none ∧ key = publicKey ∧ result.2.1.2.1.2 = some challenge := by
  cases exposed with
  | false =>
    change result ∈ support
      (Component.provider (StateT.lift (Prod.map id Word.literal <$>
        simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))) before) at supported
    obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
    simp only [StateT.run_lift, mem_support_bind_iff] at originalSupported
    obtain ⟨reply, replySupported, originalSupported⟩ := originalSupported
    simp only [support_pure, Set.mem_singleton_iff] at originalSupported
    subst original
    simp only [support_map] at replySupported
    obtain ⟨actual, _, rfl⟩ := replySupported
    cases atom
  | true =>
    change result ∈ support
      (Component.provider (early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inr key))) before) at supported
    obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
    have origin := early_encap_atom setup.baseImpl setup.kem selected pairs publicKey key challenge
      before.1.2.1 original originalSupported atom
    exact ⟨rfl, origin⟩

private theorem component_early_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge marker : MlKem768Ciphertext) (query : (Routed KemSK).Domain)
    (before : State n source P KemSK) (present : before.1.2.1.2 = some marker)
    (result : (Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      (Component.provider (early setup.baseImpl setup.kem selected pairs publicKey challenge query) before)) :
    result.2.1.2.1.2 = some marker := by
  obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
  exact early_phase_persistent setup.baseImpl setup.kem selected pairs publicKey challenge marker query
    before.1.2.1 present original originalSupported

/-- Every concrete routed query retains an existing phase, including all unexposed encapsulations. -/
theorem component_phase_persistent (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge marker : MlKem768Ciphertext) (exposed : Bool) (query : (Routed KemSK).Domain)
    (before : State n source P KemSK) (present : before.1.2.1.2 = some marker)
    (result : (Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      (Component.routedKem setup selected pairs publicKey challenge exposed query before)) :
    result.2.1.2.1.2 = some marker := by
  rcases query with (query | query)
  · cases query <;> exact component_early_phase setup selected pairs publicKey challenge marker _ before present result supported
  · cases query with
    | inl query =>
      exact component_early_phase setup selected pairs publicKey challenge marker _ before present result supported
    | inr key =>
      cases exposed with
      | true =>
        exact component_early_phase setup selected pairs publicKey challenge marker _ before present result supported
      | false =>
        change result ∈ support
          (Component.provider (StateT.lift (Prod.map id Word.literal <$>
            simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key))) before) at supported
        obtain ⟨original, originalSupported, rfl⟩ := component_provider_supported _ before result supported
        simp only [StateT.run_lift, mem_support_bind_iff] at originalSupported
        obtain ⟨reply, _, originalSupported⟩ := originalSupported
        simp only [support_pure, Set.mem_singleton_iff] at originalSupported
        subst original
        exact present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_encap_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_encap_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_phase_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_phase_persistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_encap_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_encap_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_decaps_atom' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_decaps_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_decaps_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_decaps_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_create_fresh' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_create_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_create_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_create_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_decaps_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_decaps_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_encap_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_encap_atom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_phase_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_phase_persistent

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_phase_persistent includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_phase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_encap_atom includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ordinary_encap_literal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_decaps_atom includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_decaps_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_create_fresh includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.pool_create_fresh]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_decaps_atom includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_decaps_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_encap_atom includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_encap_atom]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_phase_persistent includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.early_phase_persistent]
