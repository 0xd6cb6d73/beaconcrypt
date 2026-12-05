-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider
/-! Every actual exposed Server getter installs the private used phase, including its first nonmatching reply. This is the positive source progress fact paired with later literal exclusion; no packet/key/input injectivity is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
variable {I KemSK T : Type} {base : OracleSpec I}

/-- The actual exposed getter always leaves its first-use phase present, whether its reply is protected or literal. -/
theorem early_getter (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey key : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (result : (MlKem768Ciphertext × Word) × RegistrationNativeSecretWordKemProvider.State KemSK)
    (supported : result ∈ support ((RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge (.inr (.inr key))).run before)) :
    result.2.2.isSome := by
  rcases before with ⟨pool, marker⟩
  cases marker with
  | some marker =>
    rw [RegistrationNativePlatformPublicAdapterArchivalWordNoAtomProvider.early_phase baseImpl kem selected pairs publicKey challenge
      (.inr (.inr key)) (pool, some marker) (by rfl) result supported]
    rfl
  | none =>
    simp only [RegistrationNativeSecretWordKemEarly.early, StateT.run, mem_support_bind_iff] at supported
    obtain ⟨_dummy, _sampled, continued⟩ := supported
    by_cases matching : key = publicKey
    · simp only [matching, ite_true, pure_bind, mem_support_pure_iff] at continued
      have marked : result.2.2 = some challenge := congrArg (fun value => value.2.2) continued
      rw [marked]
      rfl
    · simp only [matching, ite_false, mem_support_bind_iff] at continued
      obtain ⟨reply, _called, returned⟩ := continued
      simp only [mem_support_pure_iff] at returned
      have marked : result.2.2 = some challenge := congrArg (fun value => value.2.2) returned
      rw [marked]
      rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (other : QueryImpl RegistrationNativeKemInterface.OtherSpec (StateT T ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)

private theorem primitive_getter (key : MlKem768PublicKey)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK))
    (result : (MlKem768Ciphertext × Word) ×
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic setup other selected pairs publicKey challenge candidate
        (.inl (.inr (.inr key)))).run before)) :
    result.2.2.2.isSome := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic, StateT.run, support_map] at supported
  obtain ⟨actual, sampled, same⟩ := supported
  cases same
  exact early_getter setup.baseImpl setup.kem selected pairs publicKey key challenge before.2 actual sampled

private theorem trace_getter (key : MlKem768PublicKey)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (result : (MlKem768Ciphertext × Word) ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := T) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic setup other selected pairs publicKey challenge candidate
        (.inl (.inr (.inr key)))).run before)) :
    result.2.2.1.2.isSome := by
  obtain ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ supported
  simpa only [same] using primitive_getter setup other selected pairs publicKey challenge candidate key (before.1, before.2.1) actual sampled

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {P E : Type} {source : RegistrationNativeMldsa.Source}

/-- The same actual full Current service, private root trace and Native/P poststate record getter consumption; no caller phase premise is accepted. -/
theorem current_getter
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (key : MlKem768PublicKey)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (result : (MlKem768Ciphertext × Word) ×
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate
        (.inr (.inl (.inl (.inr (.inr key)))))).run before)) :
    result.2.2.1.2.isSome :=
  trace_getter setup (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
    selected pairs publicKey challenge candidate key before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.early_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.early_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.current_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.current_getter
