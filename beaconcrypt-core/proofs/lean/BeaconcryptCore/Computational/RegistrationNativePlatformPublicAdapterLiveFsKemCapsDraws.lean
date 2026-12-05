-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSource

/-! Per-request draw bills of the private ML-KEM pool behind the live KEM-first client (forward-secrecy lane, companion of `LiveFsKemCaps`).

The KEM-first root route runs the live forward-secrecy adversary as a client of the ordinary indexed KEM service, whose private pool generates, encapsulates to, decapsulates with and reveals ML-KEM keys. The final security statement keeps the existing resource premises `keygenBound` (ML-KEM key generation makes at most `qKeygen` draws) and `encapBound` (encapsulation makes at most `qEncap` draws) and the functional-decapsulation interface. This module derives from them, for every pool state and every ambient service, the draw bill of each private request: a key creation draws at most `qKeygen`, an encapsulation at most `qEncap`, a decapsulation nothing (present or missing handle), and a reveal nothing (`create_draws`, `encapsulate_draws`, `decapsulate_draws`, `reveal_draws`). `service_draws` states the four bills on the configured live KEM service implementation itself. The KEM-first root hops themselves use only the creation and reveal counts proved in `LiveFsKemCaps`; the IND-CCA term is the advantage of a constructed adversary and carries no runtime premise. The older `kemBound` premise constrains only the early KEM game of the related-input route, which the KEM-first route does not use, so it is not needed. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca (MlKem768PublicKey MlKem768Ciphertext)
variable {n : Nat} {I KemSK E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-! ### Per-request draw bills of the private KEM pool -/

section Draws
variable {κ Auxiliary : Type} (ambient : OracleSpec κ) (other : QueryImpl ambient (StateT Auxiliary ProbComp))

/-- A private key creation of the ordinary indexed KEM service, over any ambient service, draws at most the key-generation cap. -/
theorem create_draws (setup : Setup base KemSK) (qKeygen : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (before : Auxiliary × PqxdhLiveKemBirth.Pool KemSK) :
    ((RegistrationNativeKemInterface.source setup.baseImpl setup.kem ambient other (.inr (.inl .create))).run
      before).IsTotalQueryBound qKeygen := by
  simpa only [RegistrationNativeKemInterface.source, StateT.run, PqxdhLiveKemBirth.poolImpl, IsTotalQueryBound,
    isQueryBound_map_iff] using keygenBound

/-- An encapsulation of the ordinary indexed KEM service, over any ambient service, draws at most the encapsulation cap. -/
theorem encapsulate_draws (setup : Setup base KemSK) (qEncap : Nat)
    (encapBound : ∀ publicKey, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps publicKey)).IsTotalQueryBound qEncap)
    (key : MlKem768PublicKey) (before : Auxiliary × PqxdhLiveKemBirth.Pool KemSK) :
    ((RegistrationNativeKemInterface.source setup.baseImpl setup.kem ambient other (.inr (.inr key))).run
      before).IsTotalQueryBound qEncap := by
  simpa only [RegistrationNativeKemInterface.source, StateT.run_lift, bind_pure_comp, IsTotalQueryBound,
    isQueryBound_map_iff] using encapBound key

/-- Under the functional-decapsulation interface, a private decapsulation draws nothing, whether or not the handle exists. -/
theorem decapsulate_draws (setup : Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (handle : Nat)
    (ciphertext : MlKem768Ciphertext) (before : Auxiliary × PqxdhLiveKemBirth.Pool KemSK) :
    ((RegistrationNativeKemInterface.source setup.baseImpl setup.kem ambient other (.inr (.inl (.decapsulate handle ciphertext)))).run
      before).IsTotalQueryBound 0 := by
  cases found : before.2.keys[handle]? with
  | none => simp [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, StateT.run, IsTotalQueryBound, found]
  | some pair =>
      simp [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, StateT.run, IsTotalQueryBound, found,
        functional.exact]

/-- A private reveal draws nothing. -/
theorem reveal_draws (setup : Setup base KemSK) (handle : Nat) (before : Auxiliary × PqxdhLiveKemBirth.Pool KemSK) :
    ((RegistrationNativeKemInterface.source setup.baseImpl setup.kem ambient other (.inr (.inl (.reveal handle)))).run
      before).IsTotalQueryBound 0 := by
  simp [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, StateT.run, IsTotalQueryBound]

end Draws


/-! ### The draw bills on the live KEM service -/

section Service
variable {P R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]

/-- On the configured KEM service the live client runs on, key generation draws at most `qKeygen`, encapsulation at most `qEncap`, and decapsulation and reveal draw nothing, from the existing `keygenBound`, `encapBound` and functional-decapsulation premises. -/
theorem service_draws {setup : Setup base KemSK} {checks : Checks}
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
      (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ publicKey, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps publicKey)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (before : RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    let service := RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential
    ((service (.inr (.inl .create))).run before).IsTotalQueryBound qKeygen ∧
      (∀ key, ((service (.inr (.inr key))).run before).IsTotalQueryBound qEncap) ∧
      (∀ handle ciphertext, ((service (.inr (.inl (.decapsulate handle ciphertext)))).run before).IsTotalQueryBound 0) ∧
      (∀ handle, ((service (.inr (.inl (.reveal handle)))).run before).IsTotalQueryBound 0) := by
  dsimp only
  unfold RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation
  exact ⟨create_draws _ _ setup qKeygen keygenBound before,
    fun key => encapsulate_draws _ _ setup qEncap encapBound key before,
    fun handle ciphertext => decapsulate_draws _ _ setup functional handle ciphertext before,
    fun handle => reveal_draws _ _ setup handle before⟩

end Service

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.create_draws' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.create_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.encapsulate_draws' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.encapsulate_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.decapsulate_draws' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.decapsulate_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.reveal_draws' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.reveal_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.service_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws.service_draws
