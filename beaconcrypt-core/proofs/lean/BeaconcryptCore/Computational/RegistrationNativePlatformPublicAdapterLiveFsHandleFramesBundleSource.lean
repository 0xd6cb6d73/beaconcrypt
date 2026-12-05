-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBundleRun
/-! The complete Bundle callback has its original typed source execution, including writer effects, failure-preserving byte conversion and fresh reached-state commit. Its actual source program discharges the capability certificate internally. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

theorem bundle_source (wire : RegistrationNativeWire.Wire) (owner : Nat)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((bundleBytes <$> bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge cfg.writer owner).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks wire
          (.inr (.bundle owner)))).run (projW cfg.setup.source root before) := by
  change _ = (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed)
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program cfg.setup owner))
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.program_literal cfg.setup owner))).run
        (projW cfg.setup.source root before)
  rw [literal_program_source, literal_bundle_run, bundle_work_run]
  have compared := bundle_program_source cfg index root exposed
    (((RegistrationNativePlatformGenericBundle.program E cfg.setup source owner).run
      (maskNativeH before.1.1).beacons).run (envPartH (maskNativeH before.1.1).server.world))
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.bundle_safe cfg.setup owner
      (maskNativeH before.1.1).beacons (envPartH (maskNativeH before.1.1).server.world))
    ((maskNativeH before.1.1, before.1.2), before.2)
  have joined := congrArg (fun run => (fun actual => (bundleBytes actual.1.1.1,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconB actual.1.1.2 actual.1.2 actual.2)) <$> run) compared
  have owners : (RegistrationNativeKemServerState.mask (projW cfg.setup.source root before).1.1.1).beacons =
      (maskNativeH before.1.1).beacons := rfl
  have environment : RegistrationWorldAgreementCompiler.erase
      (RegistrationNativeKemServerState.mask (projW cfg.setup.source root before).1.1.1).server.world =
      envPartH (maskNativeH before.1.1).server.world := rfl
  simpa only [owners, environment, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_beacon_source,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.word_mask_render] using joined

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_source
