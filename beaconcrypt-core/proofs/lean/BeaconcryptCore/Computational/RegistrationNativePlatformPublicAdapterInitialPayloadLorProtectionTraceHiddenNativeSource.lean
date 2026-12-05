-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedFrontend
/-! The native literal query realization invokes the same actual hidden callback and retains its complete reply and source poststate. The checked material interpreter is not used. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State native handler)
open RegistrationNativeSecretWordCheckedFrontend (realization)
variable {n : Nat} {I KemSK A : Type} {base : OracleSpec I}
private theorem map_state_apply {S X Y : Type} (f : X → Y) (work : StateT S ProbComp X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := bind_pure_comp (Prod.map f id) (work before)
/-- Close the actual selective-hidden callback through the original guarded World and retain both reached states. -/
noncomputable def actual (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :
    QueryImpl (RegistrationNativePublicFrontend.Spec n KemSK)
      (StateT (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n) ProbComp) :=
  fun query before => (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
      ((RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) query).run before.1)).run before.2
/-- Every literal native query has the same exact actual hidden interpretation through symbolic realization. -/
theorem query_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) (before : State n KemSK) :
    Prod.map id (native candidate) <$>
      (simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge)
        (realization candidate query)).run before =
    (actual setup wire route sign seed scalar candidate selected pairs publicKey challenge query).run (native candidate before) := by
  rcases query with (message | (message | common) | kem) | record
  case inl.inr.inr =>
    have evaluated := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource.routed_source
      setup wire route sign seed scalar candidate selected pairs publicKey challenge kem before
    rcases kem with (query | key) | (query | key)
    all_goals try cases query
    all_goals simp only [realization, RegistrationNativeSecretWordKemInterface.realize,
      simulateQ_map, simulateQ_spec_query, RegistrationNativeSecretWordInterface.routedKem,
      map_state_apply, Functor.map_map, Prod.map_def, id_eq, handler,
      RegistrationNativeSecretWordKemProvider.evalReply, RegistrationNativeSecretWordKemPool.reply,
      actual, native, StateT.run] at evaluated ⊢
    all_goals exact evaluated
  case inl.inl =>
    have evaluated := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.prepare_source
      setup wire route sign seed scalar candidate selected pairs publicKey challenge (RegistrationNativeSecretWordMessage.literal message) before
    simp only [realization, simulateQ_map, simulateQ_spec_query, StateT.run,
      map_state_apply, Functor.map_map, Prod.map_def, id_eq, actual, native] at evaluated ⊢
    exact evaluated
  case inl.inr.inl.inl =>
    have evaluated := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.demand_source
      setup wire route sign seed scalar candidate selected pairs publicKey challenge (RegistrationNativeSecretWordMessage.literal message) before
    simp only [realization, simulateQ_spec_query, actual, native, StateT.run] at evaluated ⊢
    exact evaluated
  case inl.inr.inl.inr =>
    have evaluated := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source
      setup wire route sign seed scalar candidate selected pairs publicKey challenge (.inl (.inr (.inl (.inr common))))
      (by intro routed impossible; cases impossible) before
    simp only [realization, simulateQ_spec_query, actual, native, StateT.run, handler] at evaluated ⊢
    exact evaluated
  case inr =>
    have evaluated := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source
      setup wire route sign seed scalar candidate selected pairs publicKey challenge (.inr record)
      (by intro routed impossible; cases impossible) before
    simp only [realization, simulateQ_spec_query, actual, native, StateT.run, handler] at evaluated ⊢
    exact evaluated
/-- Arbitrary adaptive native code keeps every reply and complete reached hidden/World state under its literal Word realization. -/
theorem program_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) A) (before : State n KemSK) :
    Prod.map id (native candidate) <$>
      (simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge)
        (simulateQ (realization candidate) work)).run before =
    (simulateQ (actual setup wire route sign seed scalar candidate selected pairs publicKey challenge) work).run (native candidate before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (native candidate)
    (query_source setup wire route sign seed scalar candidate selected pairs publicKey challenge) work before
#guard_full_output_values actual includes [CborRecordWorldSimulation.guarded, RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSecretWordKemEarly.actual]
#guard_full_output_values query_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenRoutedSource.routed_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPrepareSource.prepare_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.demand_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinarySource.onNative_source]
#guard_full_output_values program_source includes [query_source, OracleComp.map_run_simulateQ_eq_of_query_map_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.program_source
