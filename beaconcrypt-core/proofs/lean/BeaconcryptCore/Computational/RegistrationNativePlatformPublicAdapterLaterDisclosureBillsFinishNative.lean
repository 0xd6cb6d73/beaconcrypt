-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishOpen
/-! Actual charged Beacon opening requests keep the source commitment hash count. Request-ledger updates are local state changes and the external World embedding preserves the hash category. -/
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

private theorem lift_frontend_hash (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n X)
    (cap : Nat) (bounded : work.IsQueryBoundP Hash cap)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationBeaconChargedNative.lift work :
      RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.Frontend n KemSK source X).run owners).run environment).IsQueryBoundP
      (TrustedHash (KemSK := KemSK)) cap := by
  simp only [RegistrationBeaconChargedNative.lift, StateT.run_lift, bind_pure_comp,
    StateT.run_map, Functor.map_map, isQueryBoundP_map_iff]
  apply bounded.simulateQ_of_step
  · intro query counted
    simp only [RegistrationBeaconReferenceNativeRecord.environment, isQueryBoundP_query_iff, TrustedHash]
    exact fun _ => Nat.le_refl 1
  · intro query uncounted
    simp only [RegistrationBeaconReferenceNativeRecord.environment, isQueryBoundP_query_iff, TrustedHash]
    exact fun counted => False.elim (uncounted counted)

private theorem read_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRawReceiveBridge.Spec.Domain)
    (cap : Nat)
    (bounded : (RegistrationBeaconRecordSourceProgram.read (n := n) setup.source wire.frameWrite query).IsQueryBoundP Hash cap)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationBeaconChargedNative.read (n := n) (source := source)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query).run owners).run environment).IsQueryBoundP
      (TrustedHash (KemSK := KemSK)) cap := by
  simp only [RegistrationBeaconChargedNative.read, RegistrationBeaconChargedNative.charge,
    RegistrationNativeBeaconFrontend.updateEnv, StateT.run_bind, StateT.run_lift,
    StateT.run_modify, bind_pure_comp, StateT.run_map, map_pure, pure_bind]
  exact lift_frontend_hash _ cap bounded owners _

private theorem model_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RawCtxSourceOpen.OpenSpec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((simulateQ (RegistrationBeaconChargedNative.read (n := n) (source := source)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire)
      (RegistrationRawReceiveBridge.modelAdapter (.inr query))).run owners).run environment).IsQueryBoundP
      (TrustedHash (KemSK := KemSK)) (if query.isLeft then 1 else 0) := by
  cases query <;>
    simp only [RegistrationRawReceiveBridge.modelAdapter, bind_pure_comp, simulateQ_map,
      simulateQ_spec_query, StateT.run_map, isQueryBoundP_map_iff, Sum.isLeft,
      Bool.false_eq_true, ite_true, ite_false]
  all_goals
    refine read_frontend_hash setup wire _ _ ?_ owners environment
  · rename_i bytes
    change ((fun digest => core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest)) <$>
      (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query (.inr (.hash bytes))) :
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n CtxRomAuth.CtxDigest)).IsQueryBoundP Hash 1
    simp [Hash]
  · rename_i input
    change (pure _ : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n _).IsQueryBoundP Hash 0
    trivial

/-- The actual charged native opening has one possible CTX hash, from arbitrary owners and request-ledger state. -/
theorem native_open_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (input : RawCtxWholeOwner.OpenInput)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State) setup wire)
      (.inr input)).run owners).run environment).IsQueryBoundP (TrustedHash (KemSK := KemSK)) 1 := by
  let inner := (RegistrationBeaconChargedNative.read (n := n) (source := source)
    (Auxiliary := RegistrationServerRoleBackend.State) setup wire ∘ₛ
      (RegistrationRawReceiveBridge.modelAdapter ∘ₛ RawCtxSourceOpen.openLift)).flattenStateT
  have bounded := (RawCtxSourceOpen.openInput_bounds input).1.simulateQ_run_of_step
    (impl := inner) (q := TrustedHash (n := n) (KemSK := KemSK))
    (fun query counted state => by
      cases query with
      | inl bytes =>
        simpa only [inner, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
          isQueryBoundP_map_iff, QueryImpl.apply_compose, RawCtxSourceOpen.openLift,
          simulateQ_spec_query, Sum.isLeft, ite_true] using model_frontend_hash setup wire (.inl bytes) state.1 state.2
      | inr input => cases counted)
    (fun query uncounted state => by
      cases query with
      | inl bytes => exact False.elim (uncounted rfl)
      | inr input =>
        simpa only [inner, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
          isQueryBoundP_map_iff, QueryImpl.apply_compose, RawCtxSourceOpen.openLift,
          simulateQ_spec_query, Sum.isLeft, Bool.false_eq_true, ite_false] using model_frontend_hash setup wire (.inr input) state.1 state.2)
    (owners, environment)
  dsimp only [inner] at bounded
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  simpa only [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose,
    RawCtxSourceOpen.nativeAdapter, ← QueryImpl.simulateQ_compose] using bounded

private theorem native_kdf_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (request : ratchet.SymmetricRatchetKdfRequest)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State) setup wire)
      (.inl request)).run owners).run environment).IsQueryBoundP (TrustedHash (KemSK := KemSK)) 0 := by
  rw [RegistrationBeaconChargedNative.ratchet]
  simp [RegistrationBeaconChargedNative.charge, RegistrationNativeBeaconFrontend.updateEnv,
    StateT.run_lift, bind_pure_comp, StateT.run_map]

/-- The actual output-fed native source program preserves its one-opening source allowance through every charged primitive response. -/
theorem seed_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((simulateQ (RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read
      (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State) setup wire))
      (RegistrationBeaconSeed.program setup.source descriptor output)).run owners).run environment).IsQueryBoundP
        (TrustedHash (KemSK := KemSK)) 1 := by
  let impl := (RegistrationBeaconChargedSource.primitive (RegistrationBeaconChargedNative.read
    (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State) setup wire)).flattenStateT
  have bounded := (seed_open_bound setup.source descriptor output).simulateQ_run_of_step
    (impl := impl) (q := TrustedHash (n := n) (KemSK := KemSK))
    (fun query counted state => by
      cases query with
      | inl request => cases counted
      | inr input =>
        simpa only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
          isQueryBoundP_map_iff] using native_open_hash setup wire input state.1 state.2)
    (fun query uncounted state => by
      cases query with
      | inl request =>
        simpa only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run, bind_pure_comp,
          isQueryBoundP_map_iff] using native_kdf_hash setup wire request state.1 state.2
      | inr input => exact False.elim (uncounted rfl)) (owners, environment)
  dsimp only [impl] at bounded
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  exact bounded

/-- Both source KDF accounting markers are local; the complete actual opening frontend has the same one-hash allowance as its output-fed program. -/
theorem opening_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
      (n := n) (mlSource := source) setup wire descriptor output).run owners).run environment).IsQueryBoundP
        (TrustedHash (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
  simp only [RegistrationBeaconChargedNative.charge, RegistrationNativeBeaconFrontend.updateEnv,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, bind_pure_comp, StateT.run_map, map_pure, pure_bind]
  split
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify,
      bind_pure_comp, StateT.run_map, map_pure, pure_bind]
    exact seed_frontend_hash setup wire descriptor output owners _
  · exact seed_frontend_hash setup wire descriptor output owners _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.native_open_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.native_open_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.seed_frontend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.seed_frontend_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.opening_frontend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.opening_frontend_hash
