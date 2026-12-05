-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource
/-! The genuine early provider restores its exact native reply and complete World counters under the actual coin route. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native routed)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
private theorem map_state_apply {S X Y : Type} (f : X → Y) (work : StateT S ProbComp X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := bind_pure_comp (Prod.map f id) (work before)
/-- The actual guarded World coin lift is precisely its environment coin interpreter, with both counters retained. -/
theorem coin_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) {A : Type} (work : ProbComp A)
    (before : PqxdhRecordLiftWorld.State n) :
    (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
      (simulateQ PqxdhRecordLiftInterface.coinLift work)) before =
    (simulateQ (fun coin => PqxdhRecordLiftWorld.effects (.inl coin)) work) before := by
  rw [← QueryImpl.simulateQ_compose]
  rfl
/-- Every genuine early-provider callback keeps its evaluated reply, full native pool/phase and complete counted World source. -/
theorem routed_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) (before : State n KemSK) :
    Prod.map (RegistrationNativeSecretWordKemProvider.evalReply candidate query) (native candidate) <$>
      (routed setup selected pairs publicKey challenge query).run before =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
        ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
          (.inl (.inr (.inr query)))).run (native candidate before).1)).run before.world := by
  have evaluated := congrArg (fun work =>
    (simulateQ (fun coin => PqxdhRecordLiftWorld.effects (.inl coin)) work).run before.world)
    (RegistrationNativeSecretWordKemEarly.query_source setup.baseImpl setup.kem selected pairs publicKey challenge candidate query before.kem)
  simp only [simulateQ_map, StateT.run_map] at evaluated
  simp only [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSelectiveHiddenInterpreter.onBase,
    RegistrationNativeHiddenInterpreter.handler, RegistrationNativeHiddenInterpreter.routed,
    routed, StateT.run, simulateQ_map, map_state_apply, Functor.map_map]
  rw [coin_source]
  simpa only [Functor.map_map, native, Prod.map_def, id_eq, StateT.run] using
    congrArg (Functor.map (fun result => (result.1.1,
      (({ before.frame.1 with pool := result.1.2.1, provider := result.1.2.2 }, before.frame.2), result.2)))) evaluated
#guard_full_output_values routed_source includes [RegistrationNativeSecretWordKemEarly.query_source, coin_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource.coin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource.coin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource.routed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource.routed_source
