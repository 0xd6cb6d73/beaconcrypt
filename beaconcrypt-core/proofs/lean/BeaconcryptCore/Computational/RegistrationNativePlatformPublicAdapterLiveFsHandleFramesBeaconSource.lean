-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBeaconRun
/-! Internally certified literal Beacon bodies commute with the original full wrapper. The exact source proof composes the concrete trusted leaves and fresh reached-state join; no body agreement is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

theorem beacon_literal_source
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.Quiet work)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((beaconWorkH (RegistrationNativePlatformGenericBundle.liftLegacy
        (trustedCreateH cfg.setup cfg.checks cfg.representation cfg.created
          cfg.selected cfg.pairs cfg.publicKey cfg.challenge) work)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile (beaconSource (E := E) work)
          (RegistrationNativePlatformPublicAdapterArchivalWordLiteralCreate.beacon_literal work quiet))).run
        (projW cfg.setup.source root before) := by
  rw [literal_program_source, literal_beacon_run, beacon_work_run]
  have compared := trusted_program_source cfg index root exposed
    ((work.run (maskNativeH before.1.1).beacons).run (envPartH (maskNativeH before.1.1).server.world))
    (quiet (maskNativeH before.1.1).beacons (envPartH (maskNativeH before.1.1).server.world))
    ((maskNativeH before.1.1, before.1.2), before.2)
  have joined := congrArg (fun run => (fun actual => (actual.1.1.1,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconB actual.1.1.2 actual.1.2 actual.2)) <$> run) compared
  have owners : (RegistrationNativeKemServerState.mask (projW cfg.setup.source root before).1.1.1).beacons =
      (maskNativeH before.1.1).beacons := rfl
  have environment : RegistrationWorldAgreementCompiler.erase
      (RegistrationNativeKemServerState.mask (projW cfg.setup.source root before).1.1.1).server.world =
      envPartH (maskNativeH before.1.1).server.world := rfl
  simpa only [owners, environment, RegistrationNativePlatformGenericBundle.liftLegacy, StateT.run, simulateQ_map, Functor.map_map,
    Prod.map_def, id_eq, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_source,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_mask_render] using joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_literal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.beacon_literal_source
