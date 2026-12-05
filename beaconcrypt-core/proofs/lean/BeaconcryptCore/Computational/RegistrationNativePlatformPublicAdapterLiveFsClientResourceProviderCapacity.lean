-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderProgram
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyBirth
/-! Actual reserved-provider capacity counts private births even when keys repeat and permits every reveal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity
open PqxdhKemIndCca
open RegistrationNativeSecretWordKemProvider (State)
open RegistrationNativeSecretWordKemEarlyKeys (Creates)
variable {I KemSK : Type} {base : OracleSpec I}
private noncomputable instance : DecidablePred (Creates (KemSK := KemSK)) := fun _ => Classical.propDecidable _
private theorem create_eq (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (marked : Creates (KemSK := KemSK) query) : query = .inr (.inl .create) := by
  rcases query with (other | key) | (pool | key)
  all_goals try exact marked.elim
  cases pool <;> simp_all [Creates]
/-- The actual provider grows its key list exactly once per private birth, including fallback, and never on a reveal. -/
theorem step_length (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State KemSK) (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State KemSK)
    (called : result ∈ support ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before)) :
    result.2.1.keys.length = before.1.keys.length + (if Creates (KemSK := KemSK) query then 1 else 0) := by
  by_cases creates : Creates (KemSK := KemSK) query
  · obtain rfl := create_eq query creates
    simpa only [Creates, ite_true] using (RegistrationNativeSecretWordKemEarlyBirth.create_length setup.baseImpl setup.kem selected pairs publicKey challenge before result called).2
  · simp only [RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem selected pairs publicKey challenge query creates before result called,
      creates, ite_false, Nat.add_zero]

/-- Actual reserved creation has the next concrete pair and no key-generation fallback when room is available. -/
theorem create_reserved (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (before : State KemSK) (room : before.1.keys.length < pairs.length) :
    (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inl .create))).run before =
      pure ((RegistrationNativeSecretWordKemPool.created before.1 pairs[before.1.keys.length]).1,
        ((RegistrationNativeSecretWordKemPool.created before.1 pairs[before.1.keys.length]).2, before.2)) :=
  RegistrationNativeSecretWordKemEarlyKeys.create_reserved setup.baseImpl setup.kem selected pairs publicKey challenge before _
    (List.getElem?_eq_some_iff.mpr ⟨room, rfl⟩)

/-- Every supported adaptive provider run stays within its actual source creation allowance. -/
theorem program_length {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (work : OracleComp (RegistrationNativeSecretWordKemInterface.Routed KemSK) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (Creates (KemSK := KemSK)) cap)
    (before : State KemSK) (result : Value × State KemSK)
    (called : result ∈ support ((simulateQ (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge) work).run before)) :
    result.2.1.keys.length ≤ before.1.keys.length + cap := by
  induction work using OracleComp.inductionOn generalizing cap before result with
  | pure value =>
    cases (mem_support_pure_iff _ _).mp called
    exact Nat.le_add_right _ _
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, reached, continued⟩ := called
    have size := step_length setup selected pairs publicKey challenge query before middle reached
    have later := ih middle.1 _ (bounded.2 middle.1) middle.2 result continued
    split_ifs at size later with creates
    · have positive := bounded.1.resolve_left (not_not.mpr creates)
      omega
    · omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.create_reserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.create_reserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.program_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.program_length

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyBirth.create_length,
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.create_reserved includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyKeys.create_reserved]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.program_length includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly.early includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.ordinary,
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.pool]
