-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordLenses
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
/-! The live KEM leaf runs the original early provider on its private pool and phase. The selected exposed getter and the ordinary unexposed sampler retain their exact source behavior, with Native, root trace and root cache unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
section Kem
open PqxdhKemIndCca
variable {n : Nat} {I KemSK P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Only the private provider coordinate changes while its original ProbComp coins are forwarded. -/
noncomputable def providerWorkH
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value := fun before =>
  (fun result => (result.1, ((before.1.1, (result.2, before.1.2.2)), before.2))) <$>
    simulateQ coins (work.run before.1.2.1)

/-- The original Early service acts only on its private pool/phase; ordinary unexposed getters retain their actual sampler. -/
noncomputable def kemProviderH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool) :
    QueryImpl (RegistrationNativeSecretWordKemInterface.Routed KemSK)
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .inr (.inr key) => if exposed then providerWorkH
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge (.inr (.inr key)))
    else providerWorkH (StateT.lift (Prod.map id RegistrationNativeSecretWord.Word.literal <$>
      simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)))
  | query => providerWorkH
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query)

noncomputable def kemQueryH (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (handle : Nat) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (Option KemSK) :=
  kemProviderH setup selected pairs publicKey challenge false (.inr (.inl (.reveal handle)))
end Kem

#guard_full_output_values kemProviderH includes [RegistrationNativeSecretWordKemEarly.early,
  PqxdhInitializerSecrecy.kemAmbientImpl]
#guard_full_output_values providerWorkH excludes [getNativeH, putNativeH]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.providerWorkH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.providerWorkH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemProviderH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemProviderH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemQueryH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.kemQueryH
