-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFinishObserved
/-! Actual typed Finish retains the complete original Beacon source, per-call observations and complete byte Word state. Its canonical concrete codec is the one used by both original adapters. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)

theorem typed_finish_source (publicIndex : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((typedH cfg index exposed (.inr (.finish publicIndex packet))).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire
          (.inr (.finish publicIndex packet)))).run (projectObserved cfg.setup.source root before) :=
  finish_observed_source cfg index root exposed
    (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
    publicIndex packet before prior

theorem finish_typed_source (publicIndex : Nat) (packet : Option registration.ResponsePacket) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map (Prod.map id (toObs (interp cfg root))) (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((runObservedH (typedH cfg index exposed (.inr (.finish publicIndex packet)))).run before) =
      (simulateQ (sourceWord cfg index root exposed)
        ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
          (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire
            (.inr (.finish publicIndex packet)))).run [])).run (projW cfg.setup.source root before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
  have compared := congrArg (fun work => (fun result => ((result.1, result.2.1), result.2.2)) <$> work)
    (typed_finish_source cfg index root exposed publicIndex packet ([], before) prior)
  simpa only [runObservedH, StateT.run, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
    projectObserved, toObs, List.map_nil, observedWord, interp] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typed_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.typed_finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_typed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.finish_typed_source
