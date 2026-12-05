-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFinishTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRawSource
/-! The original raw Finish always reaches its typed lifecycle with the decoded optional response. The exact reply map retains observations and the complete reached World even for malformed responses. -/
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
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput)


omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- The raw Finish conversion keeps the actual typed call even when its input conversion fails. -/
theorem low_finish_run (parsed publicIndex : Nat) (raw : Slice U8) (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.finish publicIndex raw)))).run before =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        (runObservedH (typedH cfg index
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
              (.inl (.inl (parsed, .inl (.inr (.finish publicIndex raw))))))
          (.inr (.finish publicIndex (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
            (TranscriptAuthParts.absSlice raw)))))).run before := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, simulateQ_map,
    runObservedH, StateT.run, map_apply, Functor.map_map]
  rfl

/-- The original indexed byte Finish uses the same conversion, typed execution and final reply map. -/
theorem byte_finish_run (parsed publicIndex : Nat) (raw : Slice U8) (before : StateB n source P KemSK) :
    (byteExpand cfg index root (.inl (.inl (parsed, .inl (.inr (.finish publicIndex raw)))))).run before =
      (fun result => ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$>
        (simulateQ (sourceWord cfg index root
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
              (.inl (.inl (parsed, .inl (.inr (.finish publicIndex raw)))))))
          ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
            (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks RegistrationNativeConcreteCodec.wire
              (.inr (.finish publicIndex (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire
                (TranscriptAuthParts.absSlice raw)))))).run [])).run before := by
  rw [byte_expand_low_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler, StateT.run_map]
  rfl

/-- Full actual raw Finish agrees with the unchanged original pinned source on replies, observations and all reached state fields. -/
theorem low_finish_source (parsed publicIndex : Nat) (raw : Slice U8) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map (fun reply => (reply.1, toObs (interp cfg root) reply.2))
      (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((lowH cfg index parsed (.inl (.inr (.finish publicIndex raw)))).run before) =
      (byteExpand cfg index root (.inl (.inl (parsed, .inl (.inr (.finish publicIndex raw)))))).run
        (projW cfg.setup.source root before) := by
  rw [low_finish_run, byte_finish_run]
  have compared := congrArg (fun work => (fun result =>
    ((RegistrationNativeRawAdapter.resultOption result.1.1, result.1.2), result.2)) <$> work)
    (finish_typed_source cfg index root
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
          (.inl (.inl (parsed, .inl (.inr (.finish publicIndex raw))))))
      publicIndex (RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw)) before prior)
  simpa only [simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_finish_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_finish_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_finish_source
