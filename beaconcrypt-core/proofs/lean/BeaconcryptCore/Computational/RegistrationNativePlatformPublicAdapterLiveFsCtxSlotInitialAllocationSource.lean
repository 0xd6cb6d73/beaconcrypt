-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialSourceReference

/-! Actual platform allocation retains every reached state and original coin program. Total native prefix joining preserves overflow before reservation and all allocator Rust outcomes, with no World counter charge or caller source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Original native platform work forwards its exact probability program and commits only the actual returned P over the complete reached state. -/
theorem native_platform_run {A : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (work : StateT P ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    simulateQ (CellService.impl kdf world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH work).run before) =
      (fun result => (result.1, (({before.1.1 with platform := result.2}, before.1.2), before.2))) <$>
        (work.run before.1.1.platform) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
    Functor.map_map, simulateQ_map, original_coins_source]

private theorem slot_platform_work_run {A : Type} (work : StateT P ProbComp A) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

/-- In either mode the actual compiled platform program retains every CTX coordinate and full Word while committing its actual returned P. -/
theorem slot_platform_run {A : Type}
    (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT P ProbComp A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal) ((platformWork work).run before))).run ctx =
      (fun result => ((result.1, commitPlatform result.2 before), ctx)) <$> (work.run before.1.1.platform) := by
  rw [slot_platform_work_run]
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map]
  rw [Known.coin_program_source]
  simp only [Functor.map_map]

/-- Literal native joining equals the same full-P join for every length, including checked overflow before the allocator and every actual Rust result. -/
theorem native_join_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (first second : Slice U8)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    simulateQ (CellService.impl kdf world stop + CellService.coins)
      (((AdapterSealJoinBytes.join (fun bytes capacity =>
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (allocation bytes capacity)) first second).run).run before) =
      (fun result => (result.1, (({before.1.1 with platform := result.2}, before.1.2), before.2))) <$>
        (((AdapterSealJoinBytes.join allocation first second).run).run before.1.1.platform) := by
  obtain ⟨addition, _run, size⟩ := Transport.checked_add_exact first.len second.len
  cases addition with
  | none =>
      have overflow : Usize.max < first.val.length + second.val.length := by
        simp only [Transport.absLength, Slice.len_val, Slice.length, UScalar.max_USize_eq] at size
        by_cases fits : first.val.length + second.val.length ≤ Usize.max
        · rw [ite_eq_left fits] at size
          contradiction
        · exact Nat.lt_of_not_ge fits
      rw [AdapterSealJoinBytesOverflow.shared_run _ _ _ overflow,
        AdapterSealJoinBytesOverflow.shared_run _ _ _ overflow]
      simp only [simulateQ_pure, map_pure]
  | some capacity =>
      have length : first.val.length + second.val.length = capacity.val := by
        simp only [Transport.absLength, Slice.len_val, Slice.length] at size
        split at size
        · exact (Option.some.inj size).symm
        · contradiction
      rw [AdapterSealJoinBytes.shared_run _ _ _ capacity length,
        AdapterSealJoinBytes.shared_run _ _ _ capacity length]
      simp only [simulateQ_map, native_platform_run, Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_platform_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_platform_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.slot_platform_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.slot_platform_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_join_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_join_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_platform_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.slot_platform_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_join_run includes [
  BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.shared_run,
  BeaconcryptCore.Refinement.AdapterSealJoinBytes.shared_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_platform_run]
