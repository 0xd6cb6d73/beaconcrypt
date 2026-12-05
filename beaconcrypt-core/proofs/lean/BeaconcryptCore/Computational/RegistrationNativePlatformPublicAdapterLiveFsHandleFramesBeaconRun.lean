-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesTrusted
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconRejoin
/-! Actual Beacon wrappers read the masked local state, run the original body and commit only returned local fields onto a fresh reached state. These run equations retain both masks and every private Word suffix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

theorem beacon_work_run
    (work : StateT (RegistrationNativeBeaconFrontend.State source)
      (StateT EnvH (HM (n := n) (source := source) (P := P) (KemSK := KemSK))) Value)
    (before : StateH n source P KemSK) :
    (beaconWorkH work).run before =
      (fun actual => (actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2)) <$>
        (((work.run (maskNativeH before.1.1).beacons).run
          (envPartH (maskNativeH before.1.1).server.world)).run
            ((maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [beaconWorkH, StateT.run_bind, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run,
    pure_bind, map_pure, bind_pure_comp]
  rfl

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

noncomputable def beaconSource
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value) :
    OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Value :=
  simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
      (RegistrationNativeKemBeaconCompiler.beacon work))

private theorem literal_get_run (before : StateB n source P KemSK) :
    (literalSource cfg index root exposed (.inl (.inl (.inl .get)))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask before) := by
  simpa only [literalSource, RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord] using
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_get_run cfg index root exposed before

private theorem literal_put_run (after : RegistrationNativeKemServerState.State n source)
    (before : StateB n source P KemSK) :
    (literalSource cfg index root exposed (.inl (.inl (.inl (.put after))))).run before =
      pure ((), (((RegistrationNativeKemServerState.mask after, before.1.1.2), before.1.2), before.2)) := by
  simpa only [literalSource, RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord] using
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.source_put_run cfg index root exposed after before

theorem literal_beacon_run
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (before : StateB n source P KemSK) :
    (simulateQ (literalSource cfg index root exposed) (beaconSource (E := E) work)).run before =
      (fun actual => (actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconB actual.1.1.2 actual.1.2 actual.2)) <$>
        (simulateQ (literalSource cfg index root exposed)
          (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld
            (n := n) (source := source) (E := E) (KemSK := KemSK))
            ((work.run (RegistrationNativeKemServerState.mask before.1.1.1).beacons).run
              (RegistrationWorldAgreementCompiler.erase (RegistrationNativeKemServerState.mask before.1.1.1).server.world)))).run
          (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask before) := by
  simp only [beaconSource, RegistrationNativeKemBeaconCompiler.beacon,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_map, StateT.run_map, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld, QueryImpl.simulateQ_compose]
  rw [literal_get_run cfg index root exposed before]
  simp only [pure_bind, literal_get_run cfg index root exposed,
    literal_put_run cfg index root exposed, map_pure, bind_pure_comp]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_work_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beaconSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beaconSource
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_beacon_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_beacon_run
