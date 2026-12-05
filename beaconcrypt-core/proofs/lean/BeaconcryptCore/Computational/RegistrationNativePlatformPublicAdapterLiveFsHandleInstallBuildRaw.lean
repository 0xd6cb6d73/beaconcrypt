-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRawSource
/-! The original public raw Build conversion always reaches its typed token-consuming call. Its reply map retains every observation and reached Word state, including conversion failure. -/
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

/-- The raw Build conversion keeps the actual typed call even when its input conversion fails. -/
theorem low_build_run (parsed token : Nat) (payload : Option (Slice U8)) (before : StateH n source P KemSK) :
    (lowH cfg index parsed (.inl (.inr (.build token payload)))).run before =
      (fun result => ((RegistrationNativeRawAdapter.responseOption result.1.1, result.1.2), result.2)) <$>
        (runObservedH (typedH cfg index
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
              (.inl (.inl (parsed, .inl (.inr (.build token payload))))))
          (.inr (.build token (RegistrationNativeRawAdapter.application
            (payload.map TranscriptAuthParts.absSlice)))))).run before := by
  simp only [lowH, RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, simulateQ_map,
    runObservedH, StateT.run, map_apply, Functor.map_map]
  rfl

/-- The original indexed byte Build uses the same conversion, typed execution and final reply map. -/
theorem byte_build_run (parsed token : Nat) (payload : Option (Slice U8)) (before : StateB n source P KemSK) :
    (byteExpand cfg index root (.inl (.inl (parsed, .inl (.inr (.build token payload)))))).run before =
      (fun result => ((RegistrationNativeRawAdapter.responseOption result.1.1, result.1.2), result.2)) <$>
        (simulateQ (sourceWord cfg index root
          (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
            (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
              (.inl (.inl (parsed, .inl (.inr (.build token payload)))))))
          ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
            (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler cfg.setup cfg.checks cfg.wire
              (.inr (.build token (RegistrationNativeRawAdapter.application
                (payload.map TranscriptAuthParts.absSlice)))))).run [])).run before := by
  rw [byte_expand_low_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
    RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    simulateQ_spec_query, RegistrationNativeRawAdapter.adapter, simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler, StateT.run_map]
  rfl

/-- Full actual raw Build agrees with the unchanged original pinned source on replies, observations and all reached state fields. -/
theorem low_build_source (parsed token : Nat) (payload : Option (Slice U8)) (before : StateH n source P KemSK)
    (prior : InvW cfg.setup.hmac before) :
    Prod.map (fun reply => (reply.1, toObs (interp cfg root) reply.2))
      (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
        ((lowH cfg index parsed (.inl (.inr (.build token payload)))).run before) =
      (byteExpand cfg index root (.inl (.inl (parsed, .inl (.inr (.build token payload)))))).run
        (projW cfg.setup.source root before) := by
  rw [low_build_run, byte_build_run]
  have compared := congrArg (fun work => (fun result =>
    ((RegistrationNativeRawAdapter.responseOption result.1.1, result.1.2), result.2)) <$> work)
    (build_typed_source cfg index root
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
        (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept
          (.inl (.inl (parsed, .inl (.inr (.build token payload))))))
      token (RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice)) before prior)
  simpa only [simulateQ_map, Functor.map_map, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_build_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.low_build_source
