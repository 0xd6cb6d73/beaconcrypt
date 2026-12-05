-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordHash

/-! The literal original record backend embeds its changing primitive, platform and attempted-frame states into the complete native Word. Exact run transport keeps every original callback and arbitrary adaptive continuation; it adds no query, charge, current mask or caller body/source premise. This source companion does not itself establish the compiled Slot controller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response A : Type} {base : OracleSpec I}

private def nativeCommit
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (primitive : PqxdhRecordLiftWorld.Primitive) (platform : P) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let reached := replaceSourceRecord {before.1.1.server.world.world with primitive} before
  (({reached.1.1 with platform}, before.1.2), before.2)

private theorem native_commit_initial
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    nativeCommit before before.1.1.server.world.world.primitive before.1.1.platform = before := rfl

private theorem native_commit_primitive
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (primitive : PqxdhRecordLiftWorld.Primitive) (platform : P) :
    (nativeCommit before primitive platform).1.1.server.world.world.primitive = primitive := rfl

private theorem native_commit_platform
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (primitive : PqxdhRecordLiftWorld.Primitive) (platform : P) :
    (nativeCommit before primitive platform).1.1.platform = platform := rfl

private theorem native_commit_compose
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (first second : PqxdhRecordLiftWorld.Primitive) (previous after : P) :
    nativeCommit (nativeCommit before first previous) second after = nativeCommit before second after := rfl

/-- The source companion executes the SAME actual original logged backend query and commits its complete reached primitive/platform/frame result over the same native Word. -/
noncomputable def nativeBackend
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxMixedOwner.NativeSpec
      (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
          (n := n) (source := source) (P := P) (KemSK := KemSK))) := fun query past before =>
  (fun result => ((result.1.1, result.2.2), nativeCommit before result.1.2 result.2.1)) <$>
    (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve query).run
      before.1.1.server.world.world.primitive).run (before.1.1.platform, past))

/-- Exact one-query tuple transport keeps the entire original backend result and every untouched native Word/provider/history/root coordinate. -/
theorem native_backend_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (query : RawCtxMixedOwner.NativeSpec.Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeBackend setup codec reserve query).run past).run before =
      (fun result => ((result.1.1, result.2.2), nativeCommit before result.1.2 result.2.1)) <$>
        (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve query).run
          before.1.1.server.world.world.primitive).run (before.1.1.platform, past)) := rfl

/-- The literal writer branch is exactly the already identified original full-state writer, including refused attempts and reached P. -/
theorem native_backend_writer
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame) :
    (nativeBackend setup codec reserve (.inr (.inr (.inr (.inr frame)))) :
      StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
          (n := n) (source := source) (P := P) (KemSK := KemSK)) _) = nativeWriter setup codec reserve frame := rfl

/-- The literal hash branch is exactly the original full-state ordinary hash, with no second oracle call or initial-controller charge. -/
theorem native_backend_hash
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (bytes : Pqxdh.Bytes) :
    (nativeBackend setup codec reserve (.inr (.inr (.inr (.inl bytes)))) :
      StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
          (n := n) (source := source) (P := P) (KemSK := KemSK)) _) = nativeHash setup codec reserve bytes := rfl

/-- Every actual adaptive primitive program retains its complete original reply, reached primitive/P/frames and all remaining native Word coordinates, without a caller body/frame/source certificate. -/
theorem native_backend_program_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp RawCtxMixedOwner.NativeSpec A)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((simulateQ (nativeBackend setup codec reserve) work).run past).run before =
      (fun result => ((result.1.1, result.2.2), nativeCommit before result.1.2 result.2.1)) <$>
        (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve) work).run
          before.1.1.server.world.world.primitive).run (before.1.1.platform, past)) := by
  induction work using OracleComp.inductionOn generalizing past before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure, native_commit_initial]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        native_backend_run, bind_map_left, map_bind]
      apply bind_congr
      intro actual
      simpa only [native_commit_primitive, native_commit_platform, Functor.map_map, native_commit_compose] using
        ih actual.1.1 actual.2.2 (nativeCommit before actual.1.2 actual.2.1)


private theorem backend_lift_apply {X S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := by
  change (StateT.lift work : StateT S m X).run before = _
  rw [StateT.run_lift, bind_pure_comp]

/-- Every entered original detached-seal query returns its actual AEAD body/tag, charges native.sealing ONCE and retains all cache/P/frame/Word fields, without adding any hash or marker. -/
theorem native_backend_sealing
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceSeal.AeadInput)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeBackend setup codec reserve (.inr (.inl input))).run past).run before =
      pure ((some (setup.source.crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), past),
        nativeCommit before
          ({before.1.1.server.world.world.primitive.1 with native := (Function.update
            before.1.1.server.world.world.primitive.1.native .sealing
              (before.1.1.server.world.world.primitive.1.native .sealing + 1))},
                before.1.1.server.world.world.primitive.2) before.1.1.platform) := by
  have actual := native_sealing_run setup codec input before.1.1.server.world.world.primitive
  dsimp only [StateT.run] at actual
  rw [native_backend_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend,
    RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, backend_lift_apply,
    simulateQ_map, Functor.map_map]
  rw [actual]
  simp only [simulateQ_pure, map_pure]
  rfl


private theorem primitive_opening_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (input : RawCtxSourceOpen.BaseInput) (before : PqxdhRecordLiftWorld.Primitive) :
    (PqxdhRecordLiftWorld.primitives setup codec (.inr (.inr (.inl input)))).run before =
      pure (RawCtxSourceOpen.baseOpen setup.source.crypto input,
        ({before.1 with native := Function.update before.1.native .opening (before.1.native .opening + 1)}, before.2)) := by
  have original :
      (PqxdhDeploymentNative.primitives setup codec (.inr (.inr (.inl input)))).run ((), before.2) =
        pure (RawCtxSourceOpen.baseOpen setup.source.crypto input, ((), before.2)) := by
    simp only [PqxdhDeploymentNative.primitives, RawCtxMixedShared.sharedImpl,
      QueryImpl.compose, RawCtxMixedShared.sharedAdapter, simulateQ_spec_query,
      RawCtxSharedPrimitive.nativeImpl, RawCtxSharedPrimitive.openingImpl, StateT.run]
  dsimp only [StateT.run] at original
  simp only [PqxdhRecordLiftWorld.primitives, StateT.run, RawCtxMixedOwner.callKind]
  rw [original]
  simp only [simulateQ_pure]
  rfl

/-- Every entered original base-opening query returns its exact optional plaintext, charges native.opening ONCE even on None and preserves full cache/P/frame/Word; conditional commitment entry remains separate. -/
theorem native_backend_opening
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceOpen.BaseInput)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeBackend setup codec reserve (.inr (.inr (.inl input)))).run past).run before =
      pure ((RawCtxSourceOpen.baseOpen setup.source.crypto input, past), nativeCommit before
        ({before.1.1.server.world.world.primitive.1 with native := (Function.update
          before.1.1.server.world.world.primitive.1.native .opening
            (before.1.1.server.world.world.primitive.1.native .opening + 1))},
              before.1.1.server.world.world.primitive.2) before.1.1.platform) := by
  have actual := primitive_opening_run setup codec input before.1.1.server.world.world.primitive
  dsimp only [StateT.run] at actual
  rw [native_backend_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend,
    RegistrationNativePlatformOrdinaryWorld.primitives, StateT.run, backend_lift_apply,
    simulateQ_map, Functor.map_map]
  rw [actual]
  simp only [simulateQ_pure, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_writer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_writer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_opening

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_program_run includes [
  OracleComp.inductionOn]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_sealing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_opening includes [
  BeaconcryptCore.Computational.RawCtxSourceOpen.baseOpen]
