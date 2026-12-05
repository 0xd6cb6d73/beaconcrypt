-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar
import BeaconcryptCore.Computational.PqxdhChallengeSecretRouting
/-! The actual archival Beacon agreement uses its retained local scalar and functional KEM decapsulation. Its composed Old routing reaches no KEM creation or encapsulation program, so every agreement Old callback makes zero operational coin requests. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext)

private theorem early_decapsulation_zero
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (handle : Nat)
    (ciphertext : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemProvider.State KemSK) :
    ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inl (.decapsulate handle ciphertext)))).run before).IsTotalQueryBound 0 := by
  simp only [RegistrationNativeSecretWordKemEarly.early, RegistrationNativeSecretWordKemProvider.ordinary,
    RegistrationNativeSecretWordKemProvider.pool, StateT.run]
  split
  · simp only [pure_bind, map_pure]; trivial
  · split
    · simp only [pure_bind, map_pure]; trivial
    · rw [functional.exact]
      simp only [simulateQ_pure, map_pure, pure_bind]
      trivial

variable (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem kernel_beacon_decapsulation_coins
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (handle : Nat)
    (ciphertext : MlKem768Ciphertext) (before : Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey challenge
      exposed owner oneTime (.inl (.inr (.inl (.decapsulate handle ciphertext))))).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
    StateT.run, simulateQ_map, isQueryBoundP_map_iff]
  exact RegistrationWorldCoinCompiler.env_bound _ 0
    (early_decapsulation_zero setup selected pairs publicKey challenge functional handle ciphertext before.provider) .coin

private theorem kernel_beacon_other_coins (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : Tail n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon setup selected pairs publicKey
      challenge exposed owner oneTime) (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other query)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon, StateT.run_lift,
    bind_pure_comp, isQueryBoundP_map_iff,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, simulateQ_map]
  exact RegistrationWorldCoinCompiler.env_bound _ 0
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.beacon_zero setup owner.prekeyScalar query
      ⟨owner.identitySeed, some oneTime, some owner.kemHandle⟩) .coin

/-- The complete actual Beacon Old agreement handler makes no operational coin request under the original functional-decapsulation input. -/
theorem agreement_beacon_coins
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon setup selected pairs publicKey
      challenge exposed owner oneTime query).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementBeacon, StateT.run]
  rcases query with ⟨request, marker⟩
  cases request with
  | decapsulate optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_pure]
      trivial
    | some ciphertext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
        simulateQ_map, simulateQ_spec_query, map_apply, isQueryBoundP_map_iff]
      exact kernel_beacon_decapsulation_coins setup selected pairs publicKey challenge exposed owner oneTime functional
        owner.kemHandle _ _
  | convertPublic key =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]
    exact kernel_beacon_other_coins setup selected pairs publicKey challenge exposed owner oneTime (.convertPublic key) _
  | convertSecret role =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]
    exact kernel_beacon_other_coins setup selected pairs publicKey challenge exposed owner oneTime (.convertSecret role) _
  | generate role =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]
    exact kernel_beacon_other_coins setup selected pairs publicKey challenge exposed owner oneTime (.generate role) _
  | dh request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon]
    exact kernel_beacon_other_coins setup selected pairs publicKey challenge exposed owner oneTime (.dh request) _
  | root request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.kernelBeacon]
    trivial
  | encapsulate key =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, simulateQ_pure]
    trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.agreement_beacon_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.agreement_beacon_coins
