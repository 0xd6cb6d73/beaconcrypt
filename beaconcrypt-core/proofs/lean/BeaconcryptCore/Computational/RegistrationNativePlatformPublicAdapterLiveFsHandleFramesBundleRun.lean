-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesBundleBody
/-! The complete Bundle wrappers retain the exact Rust result conversion and fresh reached-state join. Both native masks surround the original mixed World-and-writer body. -/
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

def bundleBytes (result : RustM (Option (alloc.vec.Vec U8))) : RustM (Option Pqxdh.Bytes) := do
  let optional ← result
  .ok (optional.map TranscriptAuthParts.absSlice)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)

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

theorem literal_bundle_run (owner : Nat) (before : StateB n source P KemSK) :
    (simulateQ (literalSource cfg index root exposed)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
        (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program cfg.setup owner))).run before =
      (fun actual => (bundleBytes actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconB actual.1.1.2 actual.1.2 actual.2)) <$>
        (simulateQ (literalSource cfg index root exposed) (simulateQ bundleEmbed
          (((RegistrationNativePlatformGenericBundle.program E cfg.setup source owner).run
            (RegistrationNativeKemServerState.mask before.1.1.1).beacons).run
            (RegistrationWorldAgreementCompiler.erase
              (RegistrationNativeKemServerState.mask before.1.1.1).server.world)))).run
          (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteMask before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program,
    RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
    simulateQ_map, StateT.run_map, bind_pure_comp, bundleEmbed, QueryImpl.simulateQ_compose]
  rw [literal_get_run cfg index root exposed before]
  simp only [pure_bind, literal_get_run cfg index root exposed,
    literal_put_run cfg index root exposed, map_pure, bind_pure_comp]
  rfl

theorem bundle_work_run (owner : Nat) (before : StateH n source P KemSK) :
    (bundleBytes <$> bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge cfg.writer owner).run before =
      (fun actual => (bundleBytes actual.1.1.1,
        RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinBeaconH actual.1.1.2 actual.1.2 actual.2)) <$>
        (simulateQ (bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge cfg.writer)
          (((RegistrationNativePlatformGenericBundle.program E cfg.setup source owner).run
            (maskNativeH before.1.1).beacons).run
            (envPartH (maskNativeH before.1.1).server.world))).run
          ((maskNativeH before.1.1, before.1.2), before.2) := by
  simp only [StateT.run_map, bundleH, beacon_work_run, Functor.map_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundleBytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundleBytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_bundle_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_bundle_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_work_run
