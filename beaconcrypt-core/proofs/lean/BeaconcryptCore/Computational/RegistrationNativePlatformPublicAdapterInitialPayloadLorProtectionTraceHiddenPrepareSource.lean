-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource
/-! The actual hidden preparation callback echoes only its own reference. Its symbolic/native projection retains the same complete prepared-cache and World state. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native onNative)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
/-- Actual native preparation can return only its own queried descriptor. -/
theorem native_echo (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (message : RegistrationNativeRelatedFamily.Message)
    (before : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (result : Option RegistrationNativeRelatedFamily.Message ×
      RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (supported : result ∈ support ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) (.inl (.inl message))).run before)) :
    result.1.map (fun _ => message) = result.1 := by
  simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
    RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.onKeys, RegistrationNativeHiddenService.prepare,
    StateT.run, simulateQ_pure, map_pure, mem_support_pure_iff] at supported
  cases supported
  simp only [Option.map_map, Function.comp_def]
/-- The same exact echo receipt holds after actual guarded World interpretation. -/
theorem closed_echo (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (message : RegistrationNativeRelatedFamily.Message)
    (before : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (world : PqxdhRecordLiftWorld.State n)
    (result : (Option RegistrationNativeRelatedFamily.Message ×
      RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase) × PqxdhRecordLiftWorld.State n)
    (supported : result ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
      ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) (.inl (.inl message))).run before)).run world)) :
    result.1.1.map (fun _ => message) = result.1.1 := by
  apply native_echo setup wire sign seed scalar candidate selected pairs publicKey challenge message before result.1
  apply OracleComp.support_simulateQ_run'_subset
    (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route) _ world
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst supported

/-- Actual hidden preparation is the same exact callback after symbolic reference evaluation, retaining the full reached state. -/
theorem prepare_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (message : RegistrationNativeSecretWordMessage.Message) (before : State n KemSK) :
    Prod.map (Option.map (RegistrationNativeSecretWordMessage.eval candidate)) (native candidate) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler
        setup wire route sign seed scalar candidate selected pairs publicKey challenge (.inl (.inl message))).run before =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
          (.inl (.inl (RegistrationNativeSecretWordMessage.eval candidate message)))).run (native candidate before).1)).run before.world := by
  have source := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge
    (.inl (.inl (RegistrationNativeSecretWordMessage.eval candidate message)))
    (by intro routed impossible; cases impossible) before
  have mapped := congrArg (Functor.map (Prod.map
    (Option.map (fun _ : RegistrationNativeRelatedFamily.Message => RegistrationNativeSecretWordMessage.eval candidate message)) id)) source
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler,
    StateT.run_map, Functor.map_map, Prod.map_def, id_eq, Option.map_map, Function.comp_def] at mapped ⊢
  refine mapped.trans ?_
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro result supported
  exact congrArg (fun reply => (reply, (result.1.2, result.2)))
    (closed_echo setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (RegistrationNativeSecretWordMessage.eval candidate message) (native candidate before).1 before.world result supported)

#guard_full_output_values closed_echo includes [native_echo, OracleComp.support_simulateQ_run'_subset]
#guard_full_output_values prepare_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source, closed_echo, PqxdhDeploymentEnvironmentReal.map_congr_support]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.native_echo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.native_echo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.closed_echo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.closed_echo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.prepare_source
