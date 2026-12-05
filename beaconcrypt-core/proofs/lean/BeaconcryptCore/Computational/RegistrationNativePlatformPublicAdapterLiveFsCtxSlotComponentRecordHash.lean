-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordWriter

/-! The ordinary record hash preserves the same shared-ROM query and original uniform offset, while charging native.hash exactly once. This differs from the initial controller hash-effect charge. All private histories, reached platform state and historical own-cut receipts remain together; no extra hash or source evaluator is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private theorem hash_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem primitive_hash_run {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bytes : Pqxdh.Bytes) (before : PqxdhRecordLiftWorld.Primitive) :
    (PqxdhRecordLiftWorld.primitives setup codec (.inr (.inr (.inr (.inl bytes))))).run before =
      (fun result => (some result.1.toList, ({before.1 with
        uniform := before.1.uniform + Known.hashBill bytes before.2
        native := Function.update before.1.native RawCtxMixedOwner.CallKind.hash (before.1.native .hash + 1)}, result.2))) <$>
          (ctxRandomOracle ((), bytes)).run before.2 := by
  have original := RawCtxMixedShared.shared_hash setup.source.crypto codec.frameWrite
    (RawCtxSourceHkdf.kdfImpl setup.source) bytes ((), before.2)
  dsimp only [StateT.run] at original
  have counted := Known.counted_hash_source bytes before.2 before.1.uniform
  dsimp only [StateT.run] at counted
  simp only [PqxdhRecordLiftWorld.primitives, PqxdhDeploymentNative.primitives, StateT.run]
  rw [original]
  simp only [bind_pure_comp, simulateQ_map, hash_map_apply]
  rw [counted]
  simp only [Functor.map_map, RawCtxMixedOwner.callKind]


/-- The actual ordinary hash asks the same shared oracle once, retains the attempted-frame list and applies only its original one native.hash charge. -/
noncomputable def hash (bytes : Pqxdh.Bytes) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Option Pqxdh.Bytes) := fun past before =>
  (fun result => ((some result.1.toList, past), chargeNative .hash result.2)) <$>
    ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hashWord bytes).run before)

/-- The concrete source companion runs the literal original logged hash backend and retains its complete reached primitive, P and frame list. -/
noncomputable def nativeHash {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (bytes : Pqxdh.Bytes) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK)) (Option Pqxdh.Bytes) := fun past before =>
  (fun result => ((result.1.1, result.2.2),
    (({(replaceSourceRecord {before.1.1.server.world.world with primitive := result.1.2} before).1.1
      with platform := result.2.1}, before.1.2), before.2))) <$>
      (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve
        (.inr (.inr (.inr (.inl bytes))))).run before.1.1.server.world.world.primitive).run
          (before.1.1.platform, past))

private def nativeAfterHash (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with
      uniform := record.primitive.1.uniform + Known.hashBill bytes record.primitive.2
      native := Function.update record.primitive.1.native .hash (record.primitive.1.native .hash + 1)}, cache)} before

private theorem hash_lift_apply {A S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  change (StateT.lift work : StateT S m A).run before = _
  rw [StateT.run_lift, bind_pure_comp]

private theorem native_hash_run {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (bytes : Pqxdh.Bytes)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (((nativeHash setup codec reserve bytes).run past).run before) =
      (fun result => ((some result.1.toList, past), nativeAfterHash bytes result.2 before)) <$>
        (ctxRandomOracle ((), bytes)).run before.1.1.server.world.world.primitive.2 := by
  have actual := primitive_hash_run setup codec bytes before.1.1.server.world.world.primitive
  dsimp only [StateT.run] at actual
  simp only [nativeHash, StateT.run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend,
    RegistrationNativePlatformOrdinaryWorld.primitives, hash_lift_apply, simulateQ_map, Functor.map_map]
  rw [actual]
  simp only [simulateQ_map, Functor.map_map]
  have forwarded := original_coins_source crypto world stop
    ((ctxRandomOracle ((), bytes)).run before.1.1.server.world.world.primitive.2)
  change simulateQ (CellService.impl crypto world stop + CellService.coins)
    (simulateQ (fun coin => (CellService.Spec + unifSpec).query (.inr coin))
      (ctxRandomOracle ((), bytes) before.1.1.server.world.world.primitive.2)) =
        ctxRandomOracle ((), bytes) before.1.1.server.world.world.primitive.2 at forwarded
  rw [forwarded]
  rfl


/-- The literal original logged backend has this exact full-Word run with one shared-ROM query, original hit/miss bill, one native.hash charge, SAME P and SAME attempted frames for any World and stop. -/
theorem native_hash_backend {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (bytes : Pqxdh.Bytes)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (((nativeHash setup codec reserve bytes).run past).run before) =
      (fun result => ((some result.1.toList, past), replaceSourceRecord
        {before.1.1.server.world.world with primitive :=
          ({before.1.1.server.world.world.primitive.1 with
            uniform := before.1.1.server.world.world.primitive.1.uniform +
              Known.hashBill bytes before.1.1.server.world.world.primitive.2
            native := Function.update before.1.1.server.world.world.primitive.1.native .hash
              (before.1.1.server.world.world.primitive.1.native .hash + 1)}, result.2)} before)) <$>
        (ctxRandomOracle ((), bytes)).run before.1.1.server.world.world.primitive.2 :=
  native_hash_run setup codec reserve bytes past before crypto world stop


private theorem hash_head_run (bytes : Pqxdh.Bytes)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) :
    ((hash bytes).run past).run before =
      (fun result => ((some result.1.toList, past), chargeNative .hash result.2)) <$>
        ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hashWord bytes).run before) := rfl

/-- The actual one-query hash run retains the full reached Word and CTX, exact old-cache uniform bill, one native.hash charge and unchanged attempted frames. -/
theorem hash_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (((hash bytes).run past).run before))).run ctx =
      (fun result => (((some result.1.toList, past), chargeNative .hash
        (replaceRecord (afterPublicHash bytes before.1.1.server.world.world) before)),
          (ctx.1, Known.afterHash bytes ctx.2 result.2))) <$>
            (ctxRandomOracle ((), bytes)).run ctx.2.cache := by
  rw [hash_head_run, simulateQ_map, simulateQ_map, StateT.run_map, Component.hash_word_run]
  simp only [Functor.map_map]

/-- SAME actual hash support derives complete combined Prefix and all historical own-cut frames internally; only the incoming local Prefix is required. -/
theorem hash_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (bytes : Pqxdh.Bytes) (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (((hash bytes).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [hash_head_run, simulateQ_map, simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact charge_native_prefix .hash key actual.2 actual.1.2
    (Component.hash_word_prefix decode ctxCrypto key crypto world stop direction ordinal bytes before ctx held actual reached)


/-- The ordinary hash restores the original complete native reply/frame/Word jointly with its exact reached CTX history and cache; all support/frame facts come from the same query. -/
theorem hash_source {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (bytes : Pqxdh.Bytes)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) (((hash bytes).run past).run before))).run ctx =
      (fun result => (result, (ctx.1, Known.afterHash bytes ctx.2 result.2.1.1.server.world.world.primitive.2))) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          (((nativeHash setup codec reserve bytes).run past).run (projectState key ctx.2.cache before)) := by
  have current : (projectState key ctx.2.cache before).1.1.server.world.world.primitive.2 = ctx.2.cache := by
    change Cache.restrict key before.1.1.server.world.world.primitive.2 ctx.2.cache = ctx.2.cache
    exact Cache.restrict_current key _ _ held.1
  rw [hash_run, native_hash_run, current]
  simp only [Functor.map_map]
  rw [← bind_pure_comp, ← bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro raw supported
  have newer := public_hash_domain key before.1.1.server.world.world.primitive.2 ctx.2.cache bytes held.1 raw supported
  have extension := (MldsaSharedAuthentication.query_cached bytes ctx.2.cache raw supported).1
  have frame := replace_record_source key ctx.2.cache raw.2
    (afterPublicHash bytes before.1.1.server.world.world) before held.1 newer held.2.1 extension held.2.2.1.2
  rw [after_public_hash_source key ctx.2.cache bytes before.1.1.server.world.world held.1 raw supported] at frame
  have reachedCache : (Known.afterHash bytes ctx.2 raw.2).cache = raw.2 := rfl
  rw [reachedCache, charge_native_source, frame]
  simp only [nativeAfterHash, current]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.hashWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.chargeNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeHash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_source includes [
  BeaconcryptCore.Computational.RawCtxMixedShared.shared_hash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_source includes [
  OracleComp.bind_congr_of_forall_mem_support,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.replace_record_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.hash_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.hash_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_prefix]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_hash_backend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_hash_backend

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_hash_backend includes [
  BeaconcryptCore.Computational.RawCtxMixedShared.shared_hash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.counted_hash_source]
