-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend
/-! Actual selective-hidden callbacks outside the routed KEM interface preserve their native pool and phase, including all material-service and World outcomes. This is a local source fact used to justify the hidden Word backend's native state projection. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
/-- Native material, publication, environment and record callbacks retain the full actual KEM state. -/
theorem native_quiet (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain)
    (ordinary : ∀ routed, query ≠ .inl (.inr (.inr routed)))
    (before : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (result : (RegistrationNativePublicFrontend.Spec n KemSK).Range query ×
      RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (supported : result ∈ support ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) query).run before)) :
    result.2.1.pool = before.1.pool ∧ result.2.1.provider = before.1.provider := by
  rcases query with (message | (message | common) | routed) | record
  · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
      RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.onKeys,
      StateT.run, Functor.map_map, support_map] at supported
    obtain ⟨reached, _actual, rfl⟩ := supported
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onKeys,
      StateT.run, support_map] at supported
    obtain ⟨reached, _actual, rfl⟩ := supported
    exact ⟨rfl, rfl⟩
  · rcases common with publication | effect
    · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
        RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.publication,
        StateT.run, Functor.map_map, support_map] at supported
      obtain ⟨reached, _actual, rfl⟩ := supported
      exact ⟨rfl, rfl⟩
    · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
        RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.effect,
        StateT.lift, StateT.run, bind_pure_comp, Functor.map_map, support_map] at supported
      obtain ⟨reached, _actual, rfl⟩ := supported
      exact ⟨rfl, rfl⟩
  · exact (ordinary routed rfl).elim
  · simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
      RegistrationNativeHiddenInterpreter.handler, StateT.lift, StateT.run, bind_pure_comp, Functor.map_map, support_map] at supported
    obtain ⟨reached, _actual, rfl⟩ := supported
    exact ⟨rfl, rfl⟩
/-- Actual guarded World interpretation preserves the same native pool/phase receipt and full reached World. -/
theorem closed_quiet (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain)
    (ordinary : ∀ routed, query ≠ .inl (.inr (.inr routed)))
    (before : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (world : PqxdhRecordLiftWorld.State n)
    (result : ((RegistrationNativePublicFrontend.Spec n KemSK).Range query ×
      RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase) × PqxdhRecordLiftWorld.State n)
    (supported : result ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
      ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) query).run before)).run world)) :
    result.1.2.1.pool = before.1.pool ∧ result.1.2.1.provider = before.1.provider := by
  apply native_quiet setup wire sign seed scalar candidate selected pairs publicKey challenge query ordinary before result.1
  apply OracleComp.support_simulateQ_run'_subset
    (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route) _ world
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst supported

#guard_full_output_values closed_quiet includes [native_quiet, OracleComp.support_simulateQ_run'_subset]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame.native_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame.native_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame.closed_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrame.closed_quiet
