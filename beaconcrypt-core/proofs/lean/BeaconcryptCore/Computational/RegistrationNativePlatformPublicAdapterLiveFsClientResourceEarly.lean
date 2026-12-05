-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord
import BeaconcryptCore.Computational.CtxComputationalSecurity
/-! The actual exposed early KEM getter retains its unused 32-byte source sample. Nonmatching encapsulation keeps its genuine primitive draw bill; later phases do not repeat the sample. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly
open PqxdhKemIndCca
variable {I KemSK : Type} {base : OracleSpec I}

/-- The exact first exposed source getter pays32 draws, and only a nonmatching public key adds genuine encapsulation draws. -/
theorem encapsulation_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey key : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (before : RegistrationNativeSecretWordKemProvider.State KemSK)
    (qEncap : Nat)
    (encapBound : ∀ candidate, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps candidate)).IsTotalQueryBound qEncap) :
    ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
      (.inr (.inr key))).run before).IsTotalQueryBound
      (if before.2.isNone then 32 + (if key = publicKey then 0 else qEncap) else qEncap) := by
  cases phase : before.2
  all_goals simp [RegistrationNativeSecretWordKemEarly.early, phase, StateT.run]
  case none =>
    refine isTotalQueryBound_bind (n₁ := 32) (n₂ := if key = publicKey then 0 else qEncap)
      (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32) (fun _ => ?_)
    by_cases sameKey : key = publicKey
    all_goals simp [sameKey, IsTotalQueryBound, isQueryBound_map_iff]
    exact encapBound key
  case some =>
    simpa only [RegistrationNativeSecretWordKemProvider.ordinary, IsTotalQueryBound, isQueryBound_map_iff] using encapBound key

variable {n : Nat} {E P : Type} {source : RegistrationNativeMldsa.Source}

/-- The actual selected/ordinary mode charges that early sample only on the exposed route; unexposed encapsulation is the genuine sampler. -/
theorem mode_encapsulation_draws (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient
      (n := n) (source := source) (E := E))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native
        (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey key : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := source) (P := P) (KemSK := KemSK))
    (qEncap : Nat)
    (encapBound : ∀ candidate, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps candidate)).IsTotalQueryBound qEncap) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed
      (.inr (.inr (.inr key)))).run before).IsTotalQueryBound
      (if exposed then (if before.2.1.2.isNone then 32 + (if key = publicKey then 0 else qEncap) else qEncap) else qEncap) := by
  cases exposed
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary]
  case true =>
    simpa [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary, StateT.run,
      IsTotalQueryBound, isQueryBound_map_iff] using
      encapsulation_draws setup selected pairs publicKey key challenge before.2.1 qEncap encapBound
  case false =>
    simpa only [IsTotalQueryBound, isQueryBound_map_iff] using encapBound key

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.mode_encapsulation_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.mode_encapsulation_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws includes [
  BeaconcryptCore.Computational.CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.mode_encapsulation_draws includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly.early includes [
  BeaconcryptCore.Computational.RegistrationNativeSecretWordKemProvider.ordinary,
  BeaconcryptCore.Computational.PqxdhInitializerSecrecy.kemAmbientImpl]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
  BeaconcryptCore.Computational.PqxdhInitializerSecrecy.kemAmbientImpl]
