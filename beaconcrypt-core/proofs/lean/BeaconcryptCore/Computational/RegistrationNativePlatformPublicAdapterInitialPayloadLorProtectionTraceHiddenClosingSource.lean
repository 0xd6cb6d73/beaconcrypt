-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource
/-! Closing actual native callback code one query at a time is the original hidden run under the same guarded World. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native handler)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource (actual)
variable {n : Nat} {I KemSK A : Type} {base : OracleSpec I}
/-- Callback closing retains the literal adaptive native program and its complete hidden/cache/World result. -/
theorem actual_program (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) A)
    (before : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
    (world : PqxdhRecordLiftWorld.State n) :
    (simulateQ (actual setup wire route sign seed scalar candidate selected pairs publicKey challenge) work).run (before, world) =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)) work).run before)).run world := by
  change (simulateQ (((CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route).mapStateTBase
    (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate))).flattenStateT) work).run (before, world) = _
  have nested := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
    (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
    (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate))
    work before world
  simpa [Functor.map_map] using
    (congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) nested).symm

/-- The literal symbolic realization is the original actual selective-hidden execution, including its full cache, coins and World history. -/
theorem source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) A) (before : State n KemSK) :
    Prod.map id (native candidate) <$>
      (simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge)
        (simulateQ (RegistrationNativeSecretWordCheckedFrontend.realization candidate) work)).run before =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)) work).run (native candidate before).1)).run before.world := by
  exact (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.program_source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge work before).trans
    (actual_program setup wire route sign seed scalar candidate selected pairs publicKey challenge work (native candidate before).1 before.world)
#guard_full_output_values actual_program includes [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
#guard_full_output_values source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.program_source, actual_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource.actual_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource.actual_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource.source
