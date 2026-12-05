-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesLowProgram
/-! Every actual public low frame callback, including invalid Create pins, agrees with the fixed indexed byte compiler on its reply, complete per-call observations and full reached private state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput)

theorem low_frame_source (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (belongs : queryClass (.low parsed query) = .frames) (before : StateH n source P KemSK) :
    Prod.map (fun reply => (reply.1, toObs (interp cfg root) reply.2)) (projW cfg.setup.source root) <$>
      simulateQ (cells cfg root) ((lowH cfg index parsed query).run before) =
      (byteExpand cfg index root (.inl (.inl (parsed, query)))).run (projW cfg.setup.source root before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byte_expand_low_run]
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))
  let program := simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query)
  have compared := typed_program_source cfg index root exposed program (raw_frame_syntax parsed query belongs) ([], before)
  have flat := congrArg (fun run => (fun actual => ((actual.1, actual.2.1), actual.2.2)) <$> run) compared
  have initial : RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved cfg.setup.source root
      ([], before) = ([], projW cfg.setup.source root before) := rfl
  rw [initial] at flat
  have packed := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
    (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord cfg index root exposed)
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks
      RegistrationNativeConcreteCodec.wire) program) [] (projW cfg.setup.source root before)
  have complete := flat.trans packed.symm
  simpa only [lowH, runObservedH, StateT.run, simulateQ_map, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectObserved, Prod.map_def, id_eq,
    program, exposed, interp] using complete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.low_frame_source
