-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreterLeaves
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly
/-! Operational source draws of the actual archival Server agreement Old interpreter. The composed Word routing can request native conversion/DH, scalar generation or encapsulation, but cannot create a KEM pool key; only the original encapsulation sampler bound is needed. -/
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
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail kernelTail agreementTail)
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar (serverCost server_draws)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S ProbComp A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem tail_other_draws (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : Tail n source KemSK P) :
    ((simulateQ (kernelTail setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other query)).run before).IsTotalQueryBound (serverCost query) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query, kernelTail, StateT.run,
    IsTotalQueryBound, isQueryBound_map_iff]
  exact server_draws setup checks representation seed query before.world.auxiliary

private theorem tail_encapsulation_draws (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap) (key : MlKem768PublicKey)
    (before : Tail n source KemSK P) :
    ((kernelTail setup checks representation seed selected pairs publicKey challenge exposed
      (.inl (.inr (.inr key)))).run before).IsTotalQueryBound (32 + qEncap) := by
  cases exposed
  · simp only [kernelTail, Bool.false_eq_true, ite_false, StateT.run_lift, bind_pure_comp,
      Functor.map_map, IsTotalQueryBound, isQueryBound_map_iff]
    exact (encapBound key).mono (by omega)
  · simp only [kernelTail, ite_true, StateT.run, IsTotalQueryBound, isQueryBound_map_iff]
    apply (RegistrationNativePlatformPublicAdapterLiveFsClientResourceEarly.encapsulation_draws setup selected pairs
      publicKey key challenge before.provider qEncap encapBound).mono
    by_cases fresh : before.provider.2.isNone <;> by_cases same : key = publicKey <;>
      simp only [fresh, same, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero] <;> omega

/-- Every actual composed Server Old callback uses at most the native32-byte scalar allowance plus the original encapsulation cap; no KEM key creation route is reachable. -/
theorem server_old_draws (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : Tail n source KemSK P) :
    ((agreementTail setup checks representation seed selected pairs publicKey challenge exposed query).run before).IsTotalQueryBound
      (32 + qEncap) := by
  simp only [agreementTail, StateT.run]
  rcases query with ⟨request, marker⟩
  cases request with
  | encapsulate optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, simulateQ_pure]
      trivial
    | some key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]
      split
      · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
          simulateQ_map, simulateQ_spec_query, map_apply, IsTotalQueryBound, isQueryBound_map_iff]
        exact tail_encapsulation_draws setup checks representation seed selected pairs publicKey challenge exposed
          qEncap encapBound _ _
      · simp only [simulateQ_pure]; trivial
  | convertPublic key =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]
    apply (tail_other_draws setup checks representation seed selected pairs publicKey challenge exposed _ _).mono
    change 0 ≤ 32 + qEncap
    omega
  | convertSecret role =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]
    apply (tail_other_draws setup checks representation seed selected pairs publicKey challenge exposed _ _).mono
    change 0 ≤ 32 + qEncap
    omega
  | generate role =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]
    apply (tail_other_draws setup checks representation seed selected pairs publicKey challenge exposed _ _).mono
    change 32 ≤ 32 + qEncap
    omega
  | dh request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]
    apply (tail_other_draws setup checks representation seed selected pairs publicKey challenge exposed _ _).mono
    change 0 ≤ 32 + qEncap
    omega
  | root request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, simulateQ_spec_query, kernelTail]
    trivial
  | decapsulate ciphertext =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, simulateQ_pure]
    trivial

/-- The exact World-external Server Old handler forwards the proved source draws as EnvEffects coins with the same retained tail. -/
theorem agreement_server_coins (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : Tail n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer setup checks representation seed
      selected pairs publicKey challenge exposed query).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (32 + qEncap) := by
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, StateT.run, ite_true] using
    (RegistrationWorldCoinCompiler.env_bound (n := n) _ (32 + qEncap)
      (server_old_draws setup checks representation seed selected pairs publicKey challenge exposed qEncap encapBound query before) .coin)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.server_old_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.server_old_draws

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.agreement_server_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.agreement_server_coins
