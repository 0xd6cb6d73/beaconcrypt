-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconPostRoots
/-! The saved-owner authenticated client composes its actual bounded agreement and post stage. The reached source root table and complete local states remain explicit, and actual support supplies the post-stage root capability internally. -/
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
variable (wire : RegistrationNativeWire.Wire) (publicIndex : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
variable (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)

noncomputable def beaconClientBodyH :
    BM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM (Option Pqxdh.Bytes)) := do
  let outcome ← simulateQ
    (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
  beaconPostH cfg.setup wire publicIndex owner
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome)

private theorem client_driver_source :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source
      (n := n) (mlSource := source) (E := E) (Auxiliary := RegistrationServerRoleBackend.State)
      cfg.setup wire publicIndex owner oneTime)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)) =
    simulateQ (beaconDriverSource cfg index owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift,
    simulateQ_spec_query, beaconDriverSource]
  rfl

theorem beacon_client_body_source
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) (prior : InvW cfg.setup.hmac before.2) :
    (fun result => ((((result.1.1.1, sourceRoots cfg.setup.source root result.2.2.1.1), result.1.1.2), result.1.2),
      projectObserved cfg.setup.source root result.2)) <$> simulateQ (cells cfg root)
        ((((beaconClientBodyH cfg index exposed wire publicIndex owner oneTime authenticated).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        ((((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source cfg.setup wire publicIndex owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)).run
            (sourceRoots cfg.setup.source root before.2.1.1)).run owners).run environment)).run
              (projectObserved cfg.setup.source root before) := by
  simp only [beaconClientBodyH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client,
    simulateQ_bind, StateT.run_bind, map_bind]
  rw [client_driver_source cfg index wire publicIndex owner oneTime authenticated]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source, StateT.run]
  have entryCompared := beacon_entry_body_source cfg index root exposed owner oneTime authenticated owners environment before prior
  simp only [StateT.run] at entryCompared
  rw [← entryCompared, bind_map_left]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro actual supported
  have reached := beacon_entry_body_inv cfg index exposed owner oneTime authenticated owners environment before actual prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  have kind := beacon_completion_kind cfg.setup.hmac actual.2.2 actual.1.1.1 reached.1 reached.2
  have compared := beacon_post_rooted_source cfg index root exposed wire publicIndex owner
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion actual.1.1.1)
    actual.1.1.2 actual.1.2 actual.2 kind
  simp only [StateT.run] at compared ⊢
  convert compared using 1
  rfl

theorem beacon_client_body_inv
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW cfg.setup.hmac before.2)
    (supported : result ∈ support
      ((((beaconClientBodyH cfg index exposed wire publicIndex owner oneTime authenticated).run owners).run environment).run before)) :
    InvW cfg.setup.hmac result.2.2 := by
  simp only [beaconClientBodyH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, first, rest⟩ := supported
  have reached := beacon_entry_body_inv cfg index exposed owner oneTime authenticated owners environment before actual prior first
  have frame := beacon_post_frame cfg.setup wire publicIndex owner
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion actual.1.1.1)
    actual.1.1.2 actual.1.2 actual.2 result rest
  exact referenceFrame_inv cfg.setup.hmac actual.2.2 result.2.2 reached.1 frame

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconClientBodyH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_client_body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_client_body_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_client_body_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_client_body_inv
