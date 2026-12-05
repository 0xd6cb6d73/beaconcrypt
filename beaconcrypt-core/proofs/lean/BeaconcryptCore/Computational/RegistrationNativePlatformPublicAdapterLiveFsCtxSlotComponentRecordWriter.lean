-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordDerive

/-! Actual raw-frame writing retains the original capacity-only platform callback, every reservation outcome and the complete reached platform state. Its native writer charge and attempted-frame journal occur even on refusal, with no record marker, current mask or additional random draw. -/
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

/-- Charge exactly one original native call without changing the cache cut, passive markers, historical receipts or any other counter. -/
def chargeNative (kind : RawCtxMixedOwner.CallKind) (before : State n source P KemSK) : State n source P KemSK :=
  let record := before.1.1.server.world.world
  let counts : SourceValue PqxdhRecordLiftWorld.Counts := fun key cache =>
    {record.primitive.1 key cache with native := (Function.update (record.primitive.1 key cache).native kind
      ((record.primitive.1 key cache).native kind + 1))}
  replaceRecord {record with primitive := (counts, record.primitive.2)} before

private def nativeCharge (kind : RawCtxMixedOwner.CallKind)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with native := (Function.update record.primitive.1.native kind
      (record.primitive.1.native kind + 1))}, record.primitive.2)} before

/-- The pure native-call charge restores the same complete original Word at every actual key and cache. -/
theorem charge_native_source (kind : RawCtxMixedOwner.CallKind) (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : State n source P KemSK) :
    projectState key cache (chargeNative kind before) = nativeCharge kind (projectState key cache before) := rfl

/-- Native-call charging retains full local Prefix, with changed counter locality derived internally. -/
theorem charge_native_prefix (kind : RawCtxMixedOwner.CallKind) (key : CtxKey)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (before : State n source P KemSK)
    (held : PrefixInv key ctx before) : PrefixInv key ctx (chargeNative kind before) := by
  rcases held with ⟨domain, present, ⟨counts, markers⟩, untouched⟩
  refine ⟨domain, present, ⟨?_, markers⟩, untouched⟩
  exact Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts)
    key before.1.1.server.world.world.primitive.2 before.1.1.server.world.world.primitive.1
    (fun _ current => {current with native := Function.update current.native kind (current.native kind + 1)}) counts

/-- The actual raw writer uses only the public reservation capacity and appends the attempted frame after every returned outcome. -/
noncomputable def writer (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Option Pqxdh.Bytes) := fun past before =>
  (fun result => ((result.1, past ++ [frame]), chargeNative .writer result.2)) <$>
    ((platformWork (RegistrationNativePlatformOrdinaryWriter.write reserve frame)).run before)

private theorem writer_head_run (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) :
    ((writer reserve frame).run past).run before =
      (fun result => ((result.1, past ++ [frame]), chargeNative .writer result.2)) <$>
        ((platformWork (RegistrationNativePlatformOrdinaryWriter.write reserve frame)).run before) := rfl


/-- The concrete source companion executes the actual original logged record backend and commits its reached primitive/platform over the same complete native Word. -/
noncomputable def nativeWriter {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK)) (Option Pqxdh.Bytes) := fun past before =>
  (fun result => ((result.1.1, result.2.2),
    (({(replaceSourceRecord {before.1.1.server.world.world with primitive := result.1.2} before).1.1
      with platform := result.2.1}, before.1.2), before.2))) <$>
      (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve
        (.inr (.inr (.inr (.inr frame))))).run before.1.1.server.world.world.primitive).run
          (before.1.1.platform, past))

private theorem native_writer_run {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeWriter setup codec reserve frame).run past).run before =
      (fun result => ((result.1, past ++ [frame]), nativeCharge .writer
        (({before.1.1 with platform := result.2}, before.1.2), before.2))) <$>
          simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins
            ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before.1.1.platform) := by
  have actual := RegistrationNativePlatformOrdinaryWorld.writer_joint setup codec reserve frame
    before.1.1.server.world.world.primitive before.1.1.platform
  dsimp only [StateT.run] at actual
  simp only [nativeWriter, StateT.run,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH,
    RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend]
  rw [actual]
  simp only [simulateQ_map, Functor.map_map]
  rfl


/-- The complete actual writer run keeps the same reservation result, reached P, attempted frame, one native charge and unchanged ENTIRE CTX. -/
theorem writer_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (((writer reserve frame).run past).run before))).run ctx =
      (fun result => (((result.1, past ++ [frame]), chargeNative .writer (commitPlatform result.2 before)), ctx)) <$>
        ((RegistrationNativePlatformOrdinaryWriter.write reserve frame).run before.1.1.platform) := by
  rw [writer_head_run, simulateQ_map, simulateQ_map, StateT.run_map, Component.slot_platform_run]
  simp only [Functor.map_map]

/-- The literal original logged backend and compiled writer agree JOINTLY on the complete reply/frame/native Word and unchanged ENTIRE CTX, including every refused reservation. -/
theorem writer_source {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) (((writer reserve frame).run past).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          (((nativeWriter setup codec reserve frame).run past).run (projectState key ctx.2.cache before)) := by
  rw [writer_run, native_writer_run, simulateQ_map, original_coins_source]
  simp only [Functor.map_map, charge_native_source, commit_platform_source]
  rfl

/-- Actual writer support derives full combined Prefix from its reached P and the one native charge, retaining ALL historical own-cut receipts and actual frame attempts. -/
theorem writer_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (frame : RawCtxReceive.DecodedFrame)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) (((writer reserve frame).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [writer_run, support_map] at supported
  obtain ⟨actual, _reached, rfl⟩ := supported
  exact charge_native_prefix .writer key ctx (commitPlatform actual.2 before)
    (commit_platform_prefix key ctx actual.2 before held)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.chargeNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.chargeNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.chargeNative excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.touch,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.chargeNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeWriter includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.slot_platform_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWorld.writer_joint,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.commit_platform_prefix]
