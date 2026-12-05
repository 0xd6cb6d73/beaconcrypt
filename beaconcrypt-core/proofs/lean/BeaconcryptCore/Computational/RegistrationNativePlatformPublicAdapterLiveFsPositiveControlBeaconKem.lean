-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlProviderBuild
/-! The actual Beacon non-getter decapsulation follows the accepted Early semantics: its selected private row and exact challenge return an atom independently of getter phase and exposure. The real transcript append and saved phase remain in the same complete reached provider state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {I KemSK : Type} {base : OracleSpec I}

/-- The literal selected-challenge decapsulation keeps the saved getter phase and appends its actual atom receipt, with no first-getter condition. -/
theorem early_selected_decap_run
    (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (pair : MlKem768PublicKey × KemSK) (found : before.1.keys[selected]? = some pair) :
    (RegistrationNativeSecretWordKemEarly.early baseImpl kem selected pairs publicKey challenge
      (.inr (.inl (.decapsulate selected challenge)))).run before =
      pure (some RegistrationNativeSecretWord.Word.atom,
        (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge)
          (some RegistrationNativeSecretWord.Word.atom) before.1, before.2)) := by
  rcases before with ⟨pool, marker⟩
  cases marker <;> simp [RegistrationNativeSecretWordKemEarly.early,
    RegistrationNativeSecretWordKemProvider.ordinary, RegistrationNativeSecretWordKemProvider.pool,
    StateT.run, found]

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}

/-- Actual H selected decapsulation changes exactly the real provider receipt, preserving Native/old reads/root cache and the saved getter phase for either exposure flag. -/
theorem kem_selected_decap_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (before : StateH n source P KemSK) (pair : MlKem768PublicKey × KemSK)
    (found : before.1.2.1.1.keys[selected]? = some pair) :
    let next := (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge)
      (some RegistrationNativeSecretWord.Word.atom) before.1.2.1.1, before.1.2.1.2)
    (kemProviderH setup selected pairs publicKey challenge exposed
      (.inr (.inl (.decapsulate selected challenge)))).run before =
      pure (some RegistrationNativeSecretWord.Word.atom,
        ((before.1.1, (next, before.1.2.2)), before.2)) := by
  dsimp only [kemProviderH, providerWorkH, StateT.run]
  have step := early_selected_decap_run setup.baseImpl setup.kem selected pairs publicKey challenge before.1.2.1 pair found
  dsimp only [StateT.run] at step
  rw [step]
  simp only [simulateQ_pure, map_pure]

/-- The actual saved-owner Beacon kernel routes its non-getter pool decapsulation to the same selected row and exact challenge. -/
theorem beacon_selected_decap_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (before : StateH n source P KemSK) (pair : MlKem768PublicKey × KemSK)
    (found : before.1.2.1.1.keys[selected]? = some pair) :
    let next := (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge)
      (some RegistrationNativeSecretWord.Word.atom) before.1.2.1.1, before.1.2.1.2)
    (beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime
      (.inl (.inr (.inl (.decapsulate selected challenge))))).run before =
      pure (some RegistrationNativeSecretWord.Word.atom,
        ((before.1.1, (next, before.1.2.2)), before.2)) :=
  kem_selected_decap_run setup selected pairs publicKey challenge exposed before pair found

set_option backward.isDefEq.respectTransparency false in
/-- The original typed-ciphertext callback returns the atom for the saved selected handle, retaining the actual complete decapsulation poststate. -/
theorem beacon_word_decap_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (marker : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (pair : MlKem768PublicKey × KemSK)
    (handle : owner.kemHandle = selected)
    (found : before.1.2.1.1.keys[selected]? = some pair) :
    let next := (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge)
      (some RegistrationNativeSecretWord.Word.atom) before.1.2.1.1, before.1.2.1.2)
    (simulateQ (beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle)
        (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray challenge)), marker))).run before =
      pure (.Some RegistrationNativeSecretWord.Word.atom,
        ((before.1.1, (next, before.1.2.2)), before.2)) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon, handle,
    (PqxdhPhase2InputBytes.ciphertext_roundtrip (PqxdhAcceptedRegistration.ciphertextArray challenge) challenge).2,
    simulateQ_map, StateT.run_map, simulateQ_spec_query]
  rw [beacon_selected_decap_run setup selected pairs publicKey challenge exposed owner oneTime before pair found]
  rfl

/-- The original Beacon journal wrapper retains the actual selected decapsulation receipt and every local owner/environment/observation/H coordinate. -/
theorem beacon_old_decap_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (marker : RegistrationNativeSecretWord.Word)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (pair : MlKem768PublicKey × KemSK) (handle : owner.kemHandle = selected)
    (found : before.2.1.2.1.1.keys[selected]? = some pair) :
    let query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain :=
      (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray challenge)), marker)
    let next := (RegistrationNativeSecretWordKemPool.record (.decapsulate selected challenge)
      (some RegistrationNativeSecretWord.Word.atom) before.2.1.2.1.1, before.2.1.2.1.2)
    ((((beaconOldH setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) =
      pure (((.Some RegistrationNativeSecretWord.Word.atom, owners),
        {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}),
        (before.1, ((before.2.1.1, (next, before.2.1.2.2)), before.2.2))) := by
  dsimp only
  rw [beaconOldH]
  simp only [beaconBaseH, StateT.run_bind, StateT.run_map, StateT.run_lift,
    StateT.run_modify, map_pure, pure_bind, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run, Functor.map_map]
  rw [beacon_word_decap_run setup selected pairs publicKey challenge exposed owner oneTime marker before.2 pair handle found]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.early_selected_decap_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.early_selected_decap_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_selected_decap_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_selected_decap_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_selected_decap_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_selected_decap_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_word_decap_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_word_decap_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_old_decap_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_old_decap_run
