-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconCommit
/-! The complete actual Finish includes the literal authenticated body and original opening and fresh-current commit boundaries. Its source equality retains all observations and state, while the actual body and final frame preserve root coherence. -/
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

theorem finish_observed_source (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((finishObservedH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish cfg.setup wire publicIndex packet)).run
          (projectObserved cfg.setup.source root before) := by
  rw [finishObservedH, beacon_finish_body_actual, beacon_observed_work_run, source_beacon_finish_run]
  simp only [simulateQ_map, Functor.map_map]
  have compared := congrArg (fun work => (fun actual => (actual.1.1.1,
    (actual.2.1, rejoinBeaconB actual.1.1.2 actual.1.2 actual.2.2))) <$> work)
    (beacon_finish_body_source cfg index root exposed wire publicIndex packet
      (maskNativeH before.2.1.1).beacons (envPartH (maskNativeH before.2.1.1).server.world)
      (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2))
      (inv_mask cfg.setup.hmac before.2 prior))
  simp only [Functor.map_map, Prod.map_def, id_eq, projectObserved, rejoin_beacon_source,
    word_mask_render] at compared ⊢
  convert compared using 1
  rfl

theorem finish_observed_inv (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option Handle) × StateH n source P KemSK))
    (prior : InvW cfg.setup.hmac before.2)
    (supported : result ∈ support
      ((finishObservedH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed wire index publicIndex packet).run before)) :
    InvW cfg.setup.hmac result.2.2 := by
  rw [finishObservedH, beacon_finish_body_actual, beacon_observed_work_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, bodySupport, rfl⟩ := supported
  have reached := beacon_finish_body_inv cfg index exposed wire publicIndex packet
    (maskNativeH before.2.1.1).beacons (envPartH (maskNativeH before.2.1.1).server.world)
    (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) actual
    (inv_mask cfg.setup.hmac before.2 prior) bodySupport
  exact referenceFrame_inv cfg.setup.hmac actual.2.2 _ reached
    (rejoin_beacon_frame actual.1.1.2 actual.1.2 actual.2.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_observed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_observed_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_observed_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_observed_inv
