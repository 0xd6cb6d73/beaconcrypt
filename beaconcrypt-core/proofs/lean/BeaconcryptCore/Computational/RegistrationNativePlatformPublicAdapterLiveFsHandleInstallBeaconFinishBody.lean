-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFinishFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconPrepareRoots
/-! The complete literal Finish body joins preparation and the saved-owner authenticated client. Its source proof retains the actual reached root table until the original source identity removes only that returned table, and its invariant follows actual supported branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
variable (wire : RegistrationNativeWire.Wire) (publicIndex : Nat) (packet : Option registration.ResponsePacket)

theorem beacon_finish_body_rooted_source
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
      projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
        ((((beaconFinishBodyH cfg index exposed wire publicIndex packet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        ((((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.source cfg.setup wire publicIndex packet)
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client).run
            (sourceRoots cfg.setup.source root before.2.1.1)).run owners).run environment)).run
              (projectObserved cfg.setup.source root before) := by
  simp only [beaconFinishBodyH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
  have prepareEq :
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.source (n := n) (mlSource := source)
        (E := E) (Auxiliary := RegistrationServerRoleBackend.State) cfg.setup wire publicIndex packet (.inl ())).run
          (sourceRoots cfg.setup.source root before.2.1.1) =
      (fun prepared => (prepared, sourceRoots cfg.setup.source root before.2.1.1)) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.prepare cfg.setup publicIndex packet := rfl
  rw [prepareEq]
  rw [← prepare_finish_rooted_source cfg index root exposed publicIndex packet owners environment before, bind_map_left]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro actual supported
  have frame := prepare_finish_frame (cfg := cfg) (owners := owners) (environment := environment) (before := before)
    publicIndex packet actual (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  have reached := referenceFrame_inv cfg.setup.hmac before.2 actual.2.2 prior frame
  rcases actual with ⟨⟨⟨prepared, returnedOwners⟩, returnedEnvironment⟩, current⟩
  dsimp only [Prod.map, id]
  cases prepared with
  | finished reply =>
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | authenticated owner oneTime authenticated =>
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreement_source]
    exact beacon_client_body_source cfg index root exposed wire publicIndex owner oneTime authenticated
      returnedOwners returnedEnvironment current reached

theorem beacon_finish_body_inv
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW cfg.setup.hmac before.2)
    (supported : result ∈ support
      ((((beaconFinishBodyH cfg index exposed wire publicIndex packet).run owners).run environment).run before)) :
    InvW cfg.setup.hmac result.2.2 := by
  simp only [beaconFinishBodyH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  have frame := prepare_finish_frame (cfg := cfg) (owners := owners) (environment := environment) (before := before)
    publicIndex packet actual first
  have reached := referenceFrame_inv cfg.setup.hmac before.2 actual.2.2 prior frame
  rcases actual with ⟨⟨⟨prepared, returnedOwners⟩, returnedEnvironment⟩, current⟩
  cases prepared with
  | finished reply =>
    simp only [StateT.run_pure, mem_support_pure_iff] at rest
    exact rest.symm ▸ reached
  | authenticated owner oneTime authenticated =>
    exact beacon_client_body_inv cfg index exposed wire publicIndex owner oneTime authenticated
      returnedOwners returnedEnvironment current result reached rest

theorem beacon_finish_body_source
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((beaconFinishBodyH cfg index exposed wire publicIndex packet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish cfg.setup wire publicIndex packet).run owners).run
          environment)).run (projectObserved cfg.setup.source root before) := by
  have rooted := beacon_finish_body_rooted_source cfg index root exposed wire publicIndex packet owners environment before prior
  have compared := congrArg (fun work => (fun result =>
    (((result.1.1.1.1, result.1.1.2), result.1.2), result.2)) <$> work) rooted
  have sourceAST := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client_source
    (n := n) (mlSource := source) (E := E) (Auxiliary := RegistrationServerRoleBackend.State)
    cfg.setup wire publicIndex packet (sourceRoots cfg.setup.source root before.2.1.1)
  have original := congrArg (fun work => (simulateQ (observedWord cfg index root exposed)
    ((work.run owners).run environment)).run (projectObserved cfg.setup.source root before)) sourceAST
  simp only [StateT.run_map, simulateQ_map, Functor.map_map, Prod.map_def, id_eq] at compared original ⊢
  exact compared.trans original

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_rooted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_rooted_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_finish_body_source
