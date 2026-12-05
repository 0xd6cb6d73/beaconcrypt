-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds
/-! Amortized actual-provider sampling charges the first-getter discard at most once through adaptive execution. The ordinary primitive bill remains a separate source-query ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderProgram
open PqxdhKemIndCca
open RegistrationNativeSecretWordKemProvider (State Phase)
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider (ordinaryCost earlyCost early_draws)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {I KemSK : Type} {base : OracleSpec I}

private def getter : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

private theorem ordinary_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (phase : Phase)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State KemSK)
    (called : result ∈ support ((RegistrationNativeSecretWordKemProvider.ordinary setup.baseImpl setup.kem selected pairs phase query).run before)) :
    result.2.2 = before.2 := by
  rcases query with (other | key) | (pool | key)
  all_goals simp only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run, support_map] at called
  all_goals rcases called with ⟨earlier, possible, rfl⟩; rfl

private theorem early_phase (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State KemSK)
    (called : result ∈ support ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before)) :
    result.2.2.isNone = if getter query then false else before.2.isNone := by
  rcases query with (other | key) | (pool | key)
  · exact congrArg Option.isNone (ordinary_phase setup selected pairs (some challenge) _ before result called)
  · exact congrArg Option.isNone (ordinary_phase setup selected pairs (some challenge) _ before result called)
  · exact congrArg Option.isNone (ordinary_phase setup selected pairs (some challenge) _ before result called)
  · cases phase : before.2 with
    | none =>
        simp only [RegistrationNativeSecretWordKemEarly.early, StateT.run, phase] at called
        obtain ⟨discarded, _, called⟩ := (mem_support_bind_iff _ _ _).mp called
        split at called
        all_goals obtain ⟨answer, _, returned⟩ := (mem_support_bind_iff _ _ _).mp called
        all_goals have exactState := (mem_support_pure_iff _ _).mp returned
        all_goals simpa only [getter, ite_true, Option.isNone_some] using
          congrArg (fun reached : (MlKem768Ciphertext × RegistrationNativeSecretWord.Word) × State KemSK => reached.2.2.isNone) exactState
    | some value =>
        have framed := ordinary_phase setup selected pairs (some challenge) (.inr (.inr key)) before result
          (by simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, phase] using called)
        simpa only [getter, ite_true, phase, Option.isNone_some] using congrArg Option.isNone framed

/-- The actual complete adaptive KEM program charges the early discard once, separately from its exact ordinary-query bill. The source ledger argument is a structural transport premise, to be instantiated internally from original public class caps. -/
theorem program_draws {Value : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (work : OracleComp (RegistrationNativeSecretWordKemInterface.Routed KemSK) Value) (cap : Nat)
    (bounded : Weighted (ordinaryCost qKeygen qEncap) work cap) (before : State KemSK) :
    ((simulateQ (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge) work).run before).IsTotalQueryBound
      (cap + if before.2.isNone then 32 else 0) := by
  induction work using OracleComp.inductionOn generalizing cap before with
  | pure value => trivial
  | query_bind query next ih =>
      rw [Weighted, isQueryBound_query_bind_iff] at bounded
      simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query,
        OracleQuery.cont_query, id_eq, monadLift_self]
      refine (isTotalQueryBound_bind_of_mem_support
        (prefixBound := ordinaryCost qKeygen qEncap query + if getter query then (if before.2.isNone then 32 else 0) else 0)
        (suffixBound := cap - ordinaryCost qKeygen qEncap query + if getter query then 0 else (if before.2.isNone then 32 else 0))
        ((early_draws setup selected pairs publicKey challenge query before qKeygen qEncap keygenBound encapBound functional).mono ?_)
        (fun reached called => ?_)).mono ?_
      · rcases query with (other | key) | (pool | key) <;>
          simp [earlyCost, getter, ordinaryCost]
        split_ifs <;> omega
      · have phase := early_phase setup selected pairs publicKey challenge query before reached called
        have later := ih reached.1 _ (bounded.2 reached.1) reached.2
        by_cases active : getter query = true <;>
          simpa only [phase, active, ite_true, ite_false, Bool.false_eq_true] using later
      · split_ifs <;> omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderProgram.program_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderProgram.program_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProviderProgram.program_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinary_draws,
  OracleComp.isTotalQueryBound_bind_of_mem_support]
