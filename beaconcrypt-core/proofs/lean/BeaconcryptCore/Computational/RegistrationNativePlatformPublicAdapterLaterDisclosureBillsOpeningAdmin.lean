-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsEffectTransport
import BeaconcryptCore.Computational.RegistrationNativePublicationCosts
/-! Actual charged first-record opening has zero administrative World requests. KDF and AEAD bodies are deterministic, the commitment uses the explicit World hash capability, and both request accounting markers are local updates on the retained native state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK X : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Every literal raw-read source request emits no administrative capability, including its commitment hash and all KDF/AEAD failures. -/
private theorem source_read_admin (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    (RegistrationBeaconRecordSourceProgram.read (n := n) kdf writer query).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 0 := by
  rcases query with request | request | bytes | input
  · simpa only [RegistrationBeaconRecordSourceProgram.read, QueryImpl.apply_compose,
      RegistrationNativePairedBeaconService.read, simulateQ_spec_query, RegistrationNativePublicationCosts.hashCost] using
      (RegistrationNativePublicationCosts.raw_bound (n := n) kdf writer (.inl request) .administrative)
  · trivial
  · simpa only [RegistrationBeaconRecordSourceProgram.read, QueryImpl.apply_compose,
      RegistrationNativePairedBeaconService.read, simulateQ_spec_query, RegistrationNativePublicationCosts.hashCost] using
      (RegistrationNativePublicationCosts.raw_bound (n := n) kdf writer (.inr (.inr (.inl bytes))) .administrative)
  · trivial

private theorem lift_frontend_admin (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n X)
    (bounded : work.IsQueryBoundP (fun effect => PqxdhRecordLiftInterface.effectKind effect = .administrative) 0)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationBeaconChargedNative.lift work :
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK source X).run owners).run environment).IsQueryBoundP
      (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  simp only [RegistrationBeaconChargedNative.lift, StateT.run_lift, bind_pure_comp,
    StateT.run_map, Functor.map_map, isQueryBoundP_map_iff]
  apply bounded.simulateQ_of_step
  · intro query counted
    simp only [RegistrationBeaconReferenceNativeRecord.environment, isQueryBoundP_query_iff, TrustedEffect]
    exact fun _ => Nat.le_refl 1
  · intro query uncounted
    simp only [RegistrationBeaconReferenceNativeRecord.environment, isQueryBoundP_query_iff, TrustedEffect]
    exact fun counted => False.elim (uncounted counted)

/-- The actual charged native reader keeps its request ledger and both states while emitting zero administrative capabilitys for every raw-read primitive. -/
private theorem read_frontend_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRawReceiveBridge.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationBeaconChargedNative.read (n := n) (source := source)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query).run owners).run environment).IsQueryBoundP
      (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  simp only [RegistrationBeaconChargedNative.read, RegistrationBeaconChargedNative.charge,
    RegistrationNativeBeaconFrontend.updateEnv, StateT.run_bind, StateT.run_lift,
    StateT.run_modify, bind_pure_comp, StateT.run_map, map_pure, pure_bind]
  exact lift_frontend_admin _ (source_read_admin setup.source wire.frameWrite query) owners _

private theorem read_program_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (work : OracleComp RegistrationRawReceiveBridge.Spec X)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((simulateQ (RegistrationBeaconChargedNative.read (n := n) (source := source)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire) work).run owners).run environment).IsQueryBoundP
      (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  let impl := (RegistrationBeaconChargedNative.read (n := n) (source := source)
    (Auxiliary := RegistrationServerRoleBackend.State) setup wire).flattenStateT
  have bounded := (isQueryBoundP_false work 0).simulateQ_run_of_step
    (impl := impl) (q := TrustedEffect (n := n) (KemSK := KemSK) .administrative)
    (fun _ impossible => impossible.elim)
    (fun query _ state => by
      simpa only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
        isQueryBoundP_map_iff] using read_frontend_admin setup wire query state.1 state.2) (owners, environment)
  dsimp only [impl] at bounded
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  exact bounded

/-- The actual output-fed seed opening program makes zero administrative capability requests through its native/model adapters and charged reader. -/
private theorem seed_frontend_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((simulateQ (RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State) setup wire))
      (RegistrationBeaconSeed.program setup.source descriptor output)).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  unfold RegistrationBeaconChargedSource.primitive
  rw [QueryImpl.simulateQ_compose]
  exact read_program_admin setup wire _ owners environment

/-- Both actual KDF accounting markers are local; the complete actual first-record opening frontend emits zero administrative capabilitys. -/
theorem opening_frontend_admin (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
      (n := n) (mlSource := source) setup wire descriptor output).run owners).run environment).IsQueryBoundP
        (TrustedEffect (KemSK := KemSK) .administrative) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
  simp only [RegistrationBeaconChargedNative.charge, RegistrationNativeBeaconFrontend.updateEnv,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_pure_comp, StateT.run_map, map_pure, pure_bind]
  split
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify,
      bind_pure_comp, StateT.run_map, map_pure, pure_bind]
    exact seed_frontend_admin setup wire descriptor output owners _
  · exact seed_frontend_admin setup wire descriptor output owners _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.opening_frontend_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.opening_frontend_admin
