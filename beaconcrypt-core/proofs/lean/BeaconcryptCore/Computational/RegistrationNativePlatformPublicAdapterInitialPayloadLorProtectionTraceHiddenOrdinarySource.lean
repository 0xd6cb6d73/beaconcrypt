-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame
/-! The concrete hidden Word backend's native projection preserves the actual complete non-KEM source callback, its reply and full hidden-cache/World poststate. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native onNative)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
/-- Every actual non-KEM callback retains its original native reply and complete adaptive poststate under the Word projection. -/
theorem onNative_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain)
    (ordinary : ∀ routed, query ≠ .inl (.inr (.inr routed))) (before : State n KemSK) :
    Prod.map id (native candidate) <$>
      (onNative setup wire route candidate
        (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) query)).run before =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) query).run (native candidate before).1)).run before.world := by
  simp only [onNative, StateT.run, Functor.map_map]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro result supported
  obtain ⟨pool, phase⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame.closed_quiet
    setup wire route sign seed scalar candidate selected pairs publicKey challenge query ordinary
    (native candidate before).1 before.world result supported
  dsimp only [native, Prod.map, id] at pool phase ⊢
  rw [← pool, ← phase]
/-- The actual hidden material request keeps every hidden/absent reply and complete reached service/cache/World state. -/
theorem demand_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (message : RegistrationNativeSecretWordMessage.Message) (before : State n KemSK) :
    Prod.map id (native candidate) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler
        setup wire route sign seed scalar candidate selected pairs publicKey challenge (.inl (.inr (.inl (.inl message))))).run before =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
          (.inl (.inr (.inl (.inl (RegistrationNativeSecretWordMessage.eval candidate message)))))).run (native candidate before).1)).run before.world := by
  exact onNative_source setup wire route sign seed scalar candidate selected pairs publicKey challenge
    (.inl (.inr (.inl (.inl (RegistrationNativeSecretWordMessage.eval candidate message)))))
    (by intro routed impossible; cases impossible) before

#guard_full_output_values onNative_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame.closed_quiet, PqxdhDeploymentEnvironmentReal.map_congr_support]
#guard_full_output_values demand_source includes [onNative_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.demand_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.demand_source
