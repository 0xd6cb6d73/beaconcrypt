-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
import BeaconcryptCore.Computational.RegistrationNativeEarlyProviderCosts
import BeaconcryptCore.Computational.RegistrationNativeKemSourceBills
/-! Literal costs of the actual candidate early KEM provider, derived from primitive source caps. Selected-ciphertext substitution is a pure reply; ordinary decapsulation retains the real primitive cost and original pool/phase state. -/
/-! Literal byte-query bills for the actual candidate KEM provider. Reserved keys and selected decapsulation replies retain their source behavior; the first exposed getter includes its discarded shared-secret draw. Only individual primitive sampler costs are inputs. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem
open PqxdhKemIndCca
variable {I KemSK : Type} {base : OracleSpec I}

/-- Candidate substitution never adds a decapsulation draw; every other reached private-key/ciphertext pair uses its original primitive sampler. -/
theorem decapsulation_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (caps : RegistrationNativeKemSourceBills.Caps setup) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (index : Nat) (ciphertext : MlKem768Ciphertext)
    (before : PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase) :
    ((RegistrationNativeSecretWordKemEarly.actualOrdinary setup.baseImpl setup.kem selected pairs challenge candidate
      (.inr (.inl (.decapsulate index ciphertext)))).run before).IsTotalQueryBound caps.decapsulate := by
  simp only [RegistrationNativeSecretWordKemEarly.actualOrdinary,RegistrationNativeKemCandidateReserved.reserved,
    StateT.run,IsTotalQueryBound,isQueryBound_map_iff]
  cases found : before.1.keys[index]? with
  | none => simp
  | some pair =>
      simp only
      split
      · simp
      · simpa only [bind_pure_comp,IsTotalQueryBound,isQueryBound_map_iff] using
          caps.decapsulate_bound pair.2 ciphertext


private theorem ordinary_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (caps : RegistrationNativeKemSourceBills.Caps setup) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK))
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePublicFrontend.RoutedKem KemSK).Domain)
    (before : PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase) :
    ((RegistrationNativeSecretWordKemEarly.actualOrdinary setup.baseImpl setup.kem selected pairs challenge candidate query).run before).IsTotalQueryBound
      (RegistrationNativeEarlyProviderCosts.providerBill caps.keygen caps.encapsulate caps.decapsulate) := by
  rcases query with (ordinary | key) | (pool | key)
  · cases ordinary <;> trivial
  · simp only [RegistrationNativeSecretWordKemEarly.actualOrdinary, RegistrationNativeKemCandidateReserved.reserved,
      RegistrationNativeKemReservation.reserved, RegistrationNativeKemInterface.source,
      RegistrationNativeSecretWordKemProvider.ambient, RegistrationNativeKemRouting.publicAmbient,
      StateT.run, StateT.lift, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff]
    exact (caps.encapsulate_bound key).mono (by unfold RegistrationNativeEarlyProviderCosts.providerBill; omega)
  · cases pool with
    | create =>
        simp only [RegistrationNativeSecretWordKemEarly.actualOrdinary, RegistrationNativeKemCandidateReserved.reserved,
          RegistrationNativeKemReservation.reserved, StateT.run, IsTotalQueryBound, isQueryBound_map_iff]
        cases pairs[before.1.keys.length]? with
        | some pair => trivial
        | none =>
            simp only [RegistrationNativeKemInterface.source, StateT.run, PqxdhLiveKemBirth.poolImpl,
              isQueryBound_map_iff]
            exact caps.keygen_bound.mono (by unfold RegistrationNativeEarlyProviderCosts.providerBill; omega)
    | reveal index =>
        simp only [RegistrationNativeSecretWordKemEarly.actualOrdinary, RegistrationNativeKemCandidateReserved.reserved,
          RegistrationNativeKemReservation.reserved, RegistrationNativeKemInterface.source,
          PqxdhLiveKemBirth.poolImpl, StateT.run, map_pure]
        trivial
    | decapsulate index ciphertext =>
        exact (decapsulation_bound setup caps selected pairs challenge candidate index ciphertext before).mono (by
          unfold RegistrationNativeEarlyProviderCosts.providerBill
          omega)
  · simp only [RegistrationNativeSecretWordKemEarly.actualOrdinary, RegistrationNativeKemCandidateReserved.reserved,
      RegistrationNativeKemReservation.reserved, RegistrationNativeKemInterface.source,
      StateT.run, StateT.lift, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff]
    exact (caps.encapsulate_bound key).mono (by unfold RegistrationNativeEarlyProviderCosts.providerBill; omega)

/-- Every actual candidate-provider query has its primitive-derived byte bill, including the first exposed getter's discard draw. -/
theorem provider_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (caps : RegistrationNativeKemSourceBills.Caps setup) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (RegistrationNativePublicFrontend.RoutedKem KemSK).Domain)
    (before : PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase) :
    ((RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate query).run before).IsTotalQueryBound
      (RegistrationNativeEarlyProviderCosts.providerBill caps.keygen caps.encapsulate caps.decapsulate) := by
  rcases query with (ordinary | key) | (pool | key)
  all_goals cases phase : before.2 with
    | some value =>
        simp only [RegistrationNativeSecretWordKemEarly.actual, StateT.run, phase]
        exact ordinary_bound setup caps selected pairs challenge candidate _ before
    | none =>
        simp only [RegistrationNativeSecretWordKemEarly.actual, StateT.run, phase]
        first
          | exact ordinary_bound setup caps selected pairs challenge candidate _ before
          | apply isTotalQueryBound_bind (n₁ := 32) (n₂ := caps.keygen + caps.encapsulate + caps.decapsulate)
            · exact CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32
            · intro discarded
              apply IsTotalQueryBound.mono (n₁ := caps.encapsulate + 0) _ (by omega)
              split
              · trivial
              · exact isTotalQueryBound_bind (caps.encapsulate_bound _) (fun _ => by trivial)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem.decapsulation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem.decapsulation_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem.provider_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformKem.provider_bound
