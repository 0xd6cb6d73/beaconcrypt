-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconRejoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree
/-! The original source Finish retains its opening read, complete body, fresh current read and final commit. Its run equation preserves the returned owners and environment alongside the freshly reached physical World and every private suffix. -/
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
open RegistrationNativePlatformPublicAdapterArchivalWordAmbient (wordAmbient)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

theorem source_beacon_commit_run
    (body : (Value × RegistrationNativeBeaconFrontend.State source) × EnvH)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (simulateQ (observedWord cfg index root exposed)
      (simulateQ wordAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before =
      pure (body.1.1, (before.1, rejoinBeaconB body.1.2 body.2 before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit, simulateQ_bind, simulateQ_spec_query,
    wordAmbient, StateT.run_bind]
  rw [observed_get_run cfg index root exposed before, pure_bind]
  rw [observed_put_run cfg index root exposed]
  simp only [pure_bind, simulateQ_pure, StateT.run_pure]
  rfl

theorem source_beacon_finish_run (wire : RegistrationNativeWire.Wire) (publicIndex : Nat)
    (packet : Option registration.ResponsePacket)
    (before : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :
    (simulateQ (observedWord cfg index root exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish cfg.setup wire publicIndex packet)).run before =
      (fun actual => (actual.1.1.1, (actual.2.1, rejoinBeaconB actual.1.1.2 actual.1.2 actual.2.2))) <$>
        (simulateQ (observedWord cfg index root exposed)
          (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish cfg.setup wire publicIndex packet).run
            (RegistrationNativeKemServerState.mask before.2.1.1.1).beacons).run
              (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.2.1.1.1).server.world))).run
                (before.1, byteMask before.2) := by
  change (simulateQ (observedWord cfg index root exposed) (do
    let opened ← wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish cfg.setup wire publicIndex packet).run
      opened.beacons).run (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ wordAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))).run before = _
  simp only [simulateQ_bind, simulateQ_spec_query, wordAmbient, StateT.run_bind]
  rw [observed_get_run cfg index root exposed before, pure_bind]
  simp only [source_beacon_commit_run, bind_pure_comp]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_commit_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_commit_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.source_beacon_finish_run
