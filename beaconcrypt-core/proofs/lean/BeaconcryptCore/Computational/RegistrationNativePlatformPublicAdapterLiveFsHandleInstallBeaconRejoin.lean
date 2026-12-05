-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFinishBody
/-! The final Beacon commit combines returned local owners and journal with the freshly reached physical World. Both original masks remain explicit, while roots, provider state, permanent receipts and observations retain their actual reached values. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

noncomputable def rejoinBeaconH (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) : StateH n source P KemSK :=
  let current := maskNativeH before.1.1
  ((maskNativeH {current with beacons := owners, server := {current.server with world := withEnvH current.server.world environment}}, before.1.2), before.2)

def rejoinBeaconB (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateB n source P KemSK) : StateB n source P KemSK :=
  let current := RegistrationNativeKemServerState.mask before.1.1.1
  (((RegistrationNativeKemServerState.mask {current with beacons := owners, server := {current.server with world := RegistrationWorldAgreementCompiler.join environment current.server.world.world.1}},
      before.1.1.2), before.1.2), before.2)

theorem native_beacon_join (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : NativeH n source P) :
    renderNative crypto root {before with beacons := owners, server := {before.server with world := withEnvH before.server.world environment}} =
      ({(renderNative crypto root before).1 with beacons := owners, server := {(renderNative crypto root before).1.server with world := RegistrationWorldAgreementCompiler.join environment (renderNative crypto root before).1.server.world.world.1}}, (renderNative crypto root before).2) := rfl

theorem rejoin_beacon_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) :
    projW crypto root (rejoinBeaconH owners environment before) =
      rejoinBeaconB owners environment (projW crypto root before) := by
  simp only [rejoinBeaconH, rejoinBeaconB, projW, renderWord, render_maskNativeH, native_beacon_join]

theorem rejoin_beacon_frame (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : StateH n source P KemSK) : ReferenceFrame before (rejoinBeaconH owners environment before) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem beacon_observed_work_run
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (beaconObservedWorkH work).run before =
      (fun actual => (actual.1.1.1, (actual.2.1, rejoinBeaconH actual.1.1.2 actual.1.2 actual.2.2))) <$>
        ((((work.run (maskNativeH before.2.1.1).beacons).run
          (envPartH (maskNativeH before.2.1.1).server.world)).run
            (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)))) := by
  simp only [beaconObservedWorkH, StateT.run_bind, lift_observed_run, StateT.run_map, get_native_run, put_native_run,
    pure_bind, map_pure, bind_pure_comp]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconB
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.native_beacon_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.native_beacon_join
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run
