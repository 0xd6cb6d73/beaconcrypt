-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly
/-! The actual symbolic private KEM provider has primitive-derived query-specific sampling allowances. Equal public keys and repeated ciphertexts retain their original routing. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider
open PqxdhKemIndCca
open RegistrationNativeSecretWordKemPool (Pool)
open RegistrationNativeSecretWordKemProvider (Phase State)
variable {I KemSK : Type} {base : OracleSpec I}

/-- Reserved creation consumes its genuine fallback sampler only when needed; decapsulation and reveal have no random query. -/
theorem pool_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (phase : Phase)
    (query : PqxdhLiveKemBirth.Query) (before : Pool KemSK) (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativeSecretWordKemProvider.pool setup.baseImpl setup.kem selected pairs phase query).run before).IsTotalQueryBound
      (match query with | .create => qKeygen | _ => 0) := by
  cases query with
  | create =>
      simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run]
      cases pairs[before.keys.length]? <;> simp only [IsTotalQueryBound, isQueryBound_map_iff]
      all_goals first | exact keygenBound | trivial
  | reveal handle => trivial
  | decapsulate handle ciphertext =>
      simp only [RegistrationNativeSecretWordKemProvider.pool, StateT.run]
      cases before.keys[handle]? <;> simp [functional.exact, IsTotalQueryBound]
      split <;> trivial

/-- Only creation and the two actual encapsulation routes can consume ordinary KEM randomness. -/
def ordinaryCost (qKeygen qEncap : Nat) : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain → Nat
  | .inr (.inl .create) => qKeygen
  | .inl (.inr _) | .inr (.inr _) => qEncap
  | _ => 0

/-- The literal ordinary symbolic provider retains each genuine primitive and every pool/transcript outcome. -/
theorem ordinary_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (phase : Phase)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativeSecretWordKemProvider.ordinary setup.baseImpl setup.kem selected pairs phase query).run before).IsTotalQueryBound
      (ordinaryCost qKeygen qEncap query) := by
  rcases query with (other | key) | (pool | key)
  · cases other <;> trivial
  · simpa only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, ordinaryCost] using encapBound key
  · simp only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff]
    cases pool <;> exact pool_draws setup selected pairs phase _ before.1 qKeygen keygenBound functional
  · simpa only [RegistrationNativeSecretWordKemProvider.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff, ordinaryCost] using encapBound key

/-- The exposed first getter keeps its literal32-byte discard sample and skips genuine encapsulation only on the actual public-key match. -/
def earlyCost (qKeygen qEncap : Nat) (publicKey : MlKem768PublicKey) (phase : Phase) :
    (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain → Nat
  | .inr (.inr key) => if phase.isNone then 32 + (if key = publicKey then 0 else qEncap) else qEncap
  | query => ordinaryCost qKeygen qEncap query

/-- Every actual early symbolic provider request has its concrete primitive bill, with no whole-provider budget supplied by the caller. -/
theorem early_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State KemSK)
    (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) :
    ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before).IsTotalQueryBound
      (earlyCost qKeygen qEncap publicKey before.2 query) := by
  rcases query with (other | key) | (pool | key)
  · simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, earlyCost] using
      ordinary_draws setup selected pairs (some challenge) (.inl (.inl other)) before
        qKeygen qEncap keygenBound encapBound functional
  · simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, earlyCost] using
      ordinary_draws setup selected pairs (some challenge) (.inl (.inr key)) before
        qKeygen qEncap keygenBound encapBound functional
  · simpa only [RegistrationNativeSecretWordKemEarly.early, StateT.run, earlyCost] using
      ordinary_draws setup selected pairs (some challenge) (.inr (.inl pool)) before
        qKeygen qEncap keygenBound encapBound functional
  · simpa only [earlyCost] using
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws setup selected pairs publicKey key
        challenge before qEncap encapBound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.pool_draws' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.pool_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinaryCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinaryCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinary_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinary_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.earlyCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.pool_draws includes [
  BeaconcryptCore.Computational.PqxdhChallengeSecretRouting.FunctionalDecapsulation.exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinary_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.pool_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.early_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceProvider.ordinary_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly.early includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.ordinary,
  BeaconcryptCore.Computational.PqxdhInitializerSecrecy.kemAmbientImpl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.pool includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemPool.created,
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemPool.record]
