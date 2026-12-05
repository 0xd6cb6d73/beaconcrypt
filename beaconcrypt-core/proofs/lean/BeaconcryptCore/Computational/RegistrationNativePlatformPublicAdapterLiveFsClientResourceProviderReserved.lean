-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider
/-! Sampling of the actual reserved provider under its remaining source birth allowance; every reveal is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved
open PqxdhKemIndCca
open RegistrationNativeSecretWordKemProvider (State Phase)
open RegistrationNativeSecretWordKemPool (Pool)
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider (ordinaryCost earlyCost)
variable {I KemSK : Type} {base : OracleSpec I}
private theorem pool_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (phase : Phase)
    (query : PqxdhLiveKemBirth.Query) (before : Pool KemSK)
    (room : query = .create → before.keys.length < pairs.length)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativeSecretWordKemProvider.pool setup.baseImpl setup.kem selected pairs phase query).run before).IsTotalQueryBound 0 := by
  cases query with
  | create =>
    simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run,
      List.getElem?_eq_some_iff.mpr ⟨room rfl, rfl⟩]
    trivial
  | reveal handle => trivial
  | decapsulate handle ciphertext =>
    simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run]
    cases before.keys[handle]? <;> simp [functional.exact, IsTotalQueryBound]
    split <;> trivial
/-- Actual reserved ordinary requests charge only genuine encapsulation, with zero creation/fallback draws. -/
theorem ordinary_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (phase : Phase)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (room : RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK) query → before.1.keys.length < pairs.length)
    (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativeSecretWordKemProvider.ordinary setup.baseImpl setup.kem selected pairs phase query).run before).IsTotalQueryBound
      (ordinaryCost 0 qEncap query) := by
  rcases query with (other | key) | (pool | key)
  · cases other <;> trivial
  · simpa only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, ordinaryCost] using encapBound key
  · simp only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff]
    cases pool with
    | create => exact pool_zero setup selected pairs phase .create before.1 (fun _ => room trivial) functional
    | reveal handle =>
      exact pool_zero setup selected pairs phase (.reveal handle) before.1
        (fun impossible => PqxdhLiveKemBirth.Query.noConfusion impossible) functional
    | decapsulate handle ciphertext =>
      exact pool_zero setup selected pairs phase (.decapsulate handle ciphertext) before.1
        (fun impossible => PqxdhLiveKemBirth.Query.noConfusion impossible) functional
  · simpa only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, ordinaryCost] using encapBound key

/-- The actual reserved early provider pays no fallback keygen, while retaining the first getter discard and genuine encapsulation. -/
theorem early_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (room : RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK) query → before.1.keys.length < pairs.length)
    (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before).IsTotalQueryBound
      (earlyCost 0 qEncap publicKey before.2 query) := by
  rcases query with (other | key) | (pool | key)
  · simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, earlyCost] using
      ordinary_draws setup selected pairs (some challenge) (.inl (.inl other)) before room qEncap encapBound functional
  · simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, earlyCost] using
      ordinary_draws setup selected pairs (some challenge) (.inl (.inr key)) before room qEncap encapBound functional
  · simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, earlyCost] using
      ordinary_draws setup selected pairs (some challenge) (.inr (.inl pool)) before room qEncap encapBound functional
  · simpa only [earlyCost] using
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws setup selected pairs publicKey key challenge before qEncap encapBound

private def getter : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain → Bool
  | .inr (.inr _) => true
  | _ => false
private theorem phase_step (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State KemSK)
    (called : result ∈ support ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before)) :
    result.2.2.isNone = if getter query then false else before.2.isNone := by
  rcases query with (other | key) | (pool | key)
  · exact congrArg Option.isNone (RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase setup.baseImpl setup.kem selected pairs publicKey challenge _ (by simp [RegistrationNativeKemRouting.IsExposed]) before result called)
  · exact congrArg Option.isNone (RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase setup.baseImpl setup.kem selected pairs publicKey challenge _ (by simp [RegistrationNativeKemRouting.IsExposed]) before result called)
  · exact congrArg Option.isNone (RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase setup.baseImpl setup.kem selected pairs publicKey challenge _ (by simp [RegistrationNativeKemRouting.IsExposed]) before result called)
  · have marked := RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.early_getter setup.baseImpl setup.kem selected pairs publicKey key challenge before result called
    cases phase : result.2.2 <;> simp_all [getter]

private noncomputable instance : DecidablePred (RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK)) := fun _ => Classical.propDecidable _
/-- Actual adaptive reserved execution pays its source encapsulation ledger plus one possible first-getter discard, with keygen charged only in preparation. -/
theorem program_draws {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (work : OracleComp (RegistrationNativeSecretWordKemInterface.Routed KemSK) Value)
    (count cap : Nat) (createdBound : work.IsQueryBoundP (RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK)) count)
    (bounded : PqxdhRecordLiftCtxProgramBounds.Weighted (ordinaryCost 0 qEncap) work cap)
    (before : State KemSK) (room : before.1.keys.length + count ≤ pairs.length) :
    ((simulateQ (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge) work).run before).IsTotalQueryBound
      (cap + if before.2.isNone then 32 else 0) := by
  induction work using OracleComp.inductionOn generalizing count cap before with
  | pure value => trivial
  | query_bind query next ih =>
    rw [PqxdhRecordLiftCtxProgramBounds.Weighted, isQueryBound_query_bind_iff] at bounded
    rw [isQueryBoundP_query_bind_iff] at createdBound
    have affordable : RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK) query → before.1.keys.length < pairs.length := by
      intro marked
      have positive := createdBound.1.resolve_left (not_not.mpr marked)
      omega
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
      OracleQuery.cont_query, id_eq, monadLift_self]
    refine (isTotalQueryBound_bind_of_mem_support
      (prefixBound := ordinaryCost 0 qEncap query + if getter query then (if before.2.isNone then 32 else 0) else 0)
      (suffixBound := cap - ordinaryCost 0 qEncap query + if getter query then 0 else (if before.2.isNone then 32 else 0))
      ((early_draws setup selected pairs publicKey challenge query before affordable qEncap encapBound functional).mono ?_)
      (fun reached called => ?_)).mono ?_
    · rcases query with (other | key) | (pool | key) <;> simp [earlyCost, getter, ordinaryCost]
      split_ifs <;> omega
    · have growth := RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length setup selected pairs publicKey challenge query before reached called
      have tailRoom : reached.2.1.keys.length + (if RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK) query then count - 1 else count) ≤ pairs.length := by
        split_ifs at growth ⊢ with creates
        · have positive := createdBound.1.resolve_left (not_not.mpr creates)
          omega
        · omega
      have phase := phase_step setup selected pairs publicKey challenge query before reached called
      have later := ih reached.1 _ _ (createdBound.2 reached.1) (bounded.2 reached.1) reached.2 tailRoom
      by_cases active : getter query = true <;>
        simpa only [phase, active, ite_true, ite_false, Bool.false_eq_true] using later
    · split_ifs <;> omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.ordinary_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.ordinary_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.early_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.early_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.program_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.program_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.ordinary_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.pool_zero,
  BeaconcryptCore.Computational.PqxdhChallengeSecretRouting.FunctionalDecapsulation.exact]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.early_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.ordinary_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.program_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.early_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.phase_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderCapacity.step_length,
  OracleComp.isTotalQueryBound_bind_of_mem_support]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderReserved.phase_step includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarlyKeys.nonexposed_phase,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAtomProvider.early_getter]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.pool includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemPool.created,
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemPool.record,
  BeaconcryptCore.Computational.PqxdhInitializerSecrecy.kemAmbientImpl]
