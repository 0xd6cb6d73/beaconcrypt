-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSealingSource

/-! The original ordinary opening runs one hash before its conditional base-open and retains the full native Word, P and frames. Malformed payload/AD issues no primitive; a commitment mismatch retains the actual hash/cache state, while a matching commitment charges one entered opening even on AEAD None. These are native source normalizers, separate from the compiled Slot callback. -/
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
variable {I Reader Response : Type} {base : OracleSpec I}

private noncomputable def openCalls
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceOpen.OpenSpec
      (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
          (n := n) (source := source) (P := P) (KemSK := KemSK)))
  | .inl bytes => nativeBackend setup codec reserve (.inr (.inr (.inr (.inl bytes))))
  | .inr input => nativeBackend setup codec reserve (.inr (.inr (.inl input)))

/-- The source companion runs precisely the original raw-input opening program through its actual ordinary hash and base-opening native backend branches. -/
noncomputable def nativeOpening
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxWholeOwner.OpenInput) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK)) (Option Pqxdh.Bytes) :=
  simulateQ (openCalls setup codec reserve) (RawCtxSourceOpen.openInput input)

private def nativeHashState (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with
      uniform := record.primitive.1.uniform + Known.hashBill bytes record.primitive.2
      native := Function.update record.primitive.1.native .hash (record.primitive.1.native .hash + 1)}, cache)} before

private def nativeOpenState
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with native := (Function.update record.primitive.1.native .opening
      (record.primitive.1.native .opening + 1))}, record.primitive.2)} before

/-- Literal mixed-source embedding preserves the actual hash/base-open program with no added query, mask or source-state condition. -/
theorem native_opening_program
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxWholeOwner.OpenInput) :
    nativeOpening (n := n) (source := source) setup codec reserve input =
      simulateQ (nativeBackend setup codec reserve)
        (simulateQ RawCtxMixedOwner.receiveLift
          (simulateQ RawCtxSourceOpen.openLift (RawCtxSourceOpen.openInput input))) := by
  rw [nativeOpening, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  rcases query with bytes | opening <;>
    simp only [openCalls, QueryImpl.compose, RawCtxSourceOpen.openLift,
      RawCtxMixedOwner.receiveLift, simulateQ_spec_query]

/-- The complete native callback is exactly the original logged backend computation, committing its actual primitive/P/frame tuple over the SAME untouched remaining Word coordinates. -/
theorem native_opening_full_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxWholeOwner.OpenInput)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeOpening setup codec reserve input).run past).run before =
      (fun result => ((result.1.1, result.2.2),
        (({(replaceSourceRecord {before.1.1.server.world.world with primitive := result.1.2} before).1.1
          with platform := result.2.1}, before.1.2), before.2))) <$>
        (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
          (simulateQ RawCtxMixedOwner.receiveLift
            (simulateQ RawCtxSourceOpen.openLift (RawCtxSourceOpen.openInput input)))).run
              before.1.1.server.world.world.primitive).run (before.1.1.platform, past)) := by
  rw [native_opening_program]
  exact native_backend_program_run setup codec reserve _ past before

private theorem native_open_slices_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxWholeOwner.OpenInput) (slices : RawCtxFrameDecoding.Slices)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (((simulateQ (openCalls setup codec reserve) (RawCtxSourceOpen.openSlices input slices)).run past).run before) =
      (fun raw =>
        let afterHash := nativeHashState (RawCtxSourceOpen.hashInput input slices) raw.2 before
        if raw.1.toList = slices.commitment then
          ((RawCtxSourceOpen.baseOpen setup.source.crypto (RawCtxSourceOpen.baseInput input slices), past),
            nativeOpenState afterHash)
        else ((none, past), afterHash)) <$>
          (ctxRandomOracle ((), RawCtxSourceOpen.hashInput input slices)).run before.1.1.server.world.world.primitive.2 := by
  simp only [RawCtxSourceOpen.openSlices, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind, openCalls, native_backend_hash]
  rw [native_hash_backend]
  simp only [bind_map_left]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro raw
  simp only [Function.comp_apply]
  by_cases matched : raw.1.toList = slices.commitment
  · simp only [matched, ite_true, simulateQ_spec_query, openCalls]
    rfl
  · simp only [matched, ite_false, simulateQ_pure, StateT.run_pure]
    rfl

/-- Every raw input retains exact parsing/AD refusal, ONE same-cache hash and its original 0/64 offset; only a matching digest enters and charges native.opening, including AEAD None. No caller admission or reply certificate is required. -/
theorem native_opening_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxWholeOwner.OpenInput)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (((nativeOpening setup codec reserve input).run past).run before) =
      match RawCtxFrameDecoding.fromPayload input.context.frame.payload with
      | none => pure ((none, past), before)
      | some slices =>
          if input.context.associatedData.length = 151 then
            (fun raw =>
              let afterHash := nativeHashState (RawCtxSourceOpen.hashInput input slices) raw.2 before
              if raw.1.toList = slices.commitment then
                ((RawCtxSourceOpen.baseOpen setup.source.crypto (RawCtxSourceOpen.baseInput input slices), past),
                  nativeOpenState afterHash)
              else ((none, past), afterHash)) <$>
                (ctxRandomOracle ((), RawCtxSourceOpen.hashInput input slices)).run before.1.1.server.world.world.primitive.2
          else pure ((none, past), before) := by
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => simp only [nativeOpening, RawCtxSourceOpen.openInput, parsed,
      simulateQ_pure, StateT.run_pure]
  | some slices =>
      by_cases admitted : input.context.associatedData.length = 151
      · simp only [nativeOpening, RawCtxSourceOpen.openInput, parsed, ite_eq_left admitted]
        exact native_open_slices_run setup codec reserve input slices past before crypto world stop
      · simp only [nativeOpening, RawCtxSourceOpen.openInput, parsed, ite_eq_right admitted,
          simulateQ_pure, StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeOpening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeOpening
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_full_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_full_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeOpening includes [
  BeaconcryptCore.Computational.RawCtxSourceOpen.openInput,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeOpening excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_program includes [
  QueryImpl.simulateQ_compose]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_full_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_hash_backend]
