-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialSuffix
import BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow

/-! Actual fallible prefix preparation commits the same returned platform state and retains every original failure and marker. The literal P-only initial client is normalized without a caller body, source or callback-bit condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E : Type}

/-- Every actual preparation failure keeps its returned P and the entered original seal marker; successful preparation continues with the same bytes. -/
noncomputable def wordPrepare (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) : ServiceM n source P KemSK (Result K) :=
  match plaintext with
  | .Single bytes => wordSealing decode writer value bytes
  | .Prefixed header application => do
      let allocated ← platformWork ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run)
      match allocated with
      | .fail error => do recordKind .seal false; pure (some (.fail error))
      | .div => do recordKind .seal false; pure (some .div)
      | .ok none => do recordKind .seal false; pure (some (.ok (.Err value.state.candidate.previous_state)))
      | .ok (some bytes) => wordSealing decode writer value bytes

/-- The allocator bookkeeping wrapper preserves the actual join, full returned P and incoming writer bit on both admission and pre-allocation overflow. -/
theorem allocation_join_run
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (first second : Slice U8) (platform : P) (entered : Bool) :
    ((AdapterSealJoinBytes.join (platformAllocation allocation) first second).run).run (platform, entered) =
      (fun result => (result.1, (result.2, entered))) <$>
        ((AdapterSealJoinBytes.join allocation first second).run).run platform := by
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
      rfl
  | some capacity =>
      have length : first.val.length + second.val.length = capacity.val := by
        simp only [Transport.absLength, Slice.len_val, Slice.length] at size
        split at size
        · exact (Option.some.inj size).symm
        · contradiction
      rw [AdapterSealJoinBytes.shared_run _ _ _ capacity length,
        AdapterSealJoinBytes.shared_run _ _ _ capacity length]
      simp only [platformAllocation, StateT.run, Functor.map_map]

private theorem prepare_bind_run {A B : Type}
    (work : QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (next : A → QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) B)
    (seen : Bool) (before : State n source P KemSK) :
    (((work >>= next).run seen).run before) = (do
      let result ← (work.run seen).run before
      ((next result.1.1).run result.1.2).run result.2) := by
  simp only [StateT.run_bind]

private theorem prepare_dispatch_run (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (header : Std.Array U8 8#usize) (application : Slice U8) (platform : P)
    (before : State n source P KemSK) :
    (((simulateQ (queries value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
      ((prepare (platformAllocation allocation) value.state.candidate.previous_state
        (.Prefixed header application) (sealing decode (platformWriter writer) value)).run
        (platform, false))).run false).run before) = (do
      let allocated ← simulateQ ctxQueries (simulateQ Known.coin
        (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run platform))
      match allocated.1 with
      | .fail error => pure (((some (.fail error), (allocated.2, false)), false), before)
      | .div => pure (((some .div, (allocated.2, false)), false), before)
      | .ok none => pure (((some (.ok (.Err value.state.candidate.previous_state)), (allocated.2, false)), false), before)
      | .ok (some bytes) =>
          (((simulateQ (queries value.material
            (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
            ((sealing decode (platformWriter writer) value bytes).run (allocated.2, false))).run false).run before)) := by
  change (((simulateQ (queries (n := n) (source := source) (P := P) (KemSK := KemSK) value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)) (do
      let allocated ← simulateQ Known.coin
        (((AdapterSealJoinBytes.join (platformAllocation allocation) (Std.Array.to_slice header) application).run).run
          (platform, false))
      match allocated.1 with
      | .fail error => pure (some (.fail error), allocated.2)
      | .div => pure (some .div, allocated.2)
      | .ok none => pure (some (.ok (.Err value.state.candidate.previous_state)), allocated.2)
      | .ok (some bytes) => (sealing decode (platformWriter writer) value bytes).run allocated.2)).run false).run before) = _
  rw [simulateQ_bind, prepare_bind_run, coin_word_run, allocation_join_run]
  simp only [simulateQ_map, bind_map_left]
  apply bind_congr
  intro allocated
  cases allocated.1 with
  | fail error => simp only [simulateQ_pure, StateT.run_pure]
  | div => simp only [simulateQ_pure, StateT.run_pure]
  | ok reply => cases reply <;> simp only [simulateQ_pure, StateT.run_pure]

private theorem prepare_platform_run {A : Type} (work : StateT P ProbComp A) (before : State n source P KemSK) :
    (platformWork work).run before =
      (fun result => (result.1, commitPlatform result.2 before)) <$>
        simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.platform)) := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map]
  rfl

private theorem prepare_kind_run (before : State n source P KemSK) :
    (recordKind .seal false).run before = pure ((), recordKindState .seal false before) := rfl

/-- The original fallible P-only preparation and temporary bits equal full-Word preparation for every allocator result, with reached P rejoined internally. -/
theorem prepare_word_run (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) (platform : P) (before : State n source P KemSK) :
    (fun result => finishClient result.1 result.2) <$>
      (((simulateQ (queries value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
        ((prepare (platformAllocation allocation) value.state.candidate.previous_state plaintext
          (sealing decode (platformWriter writer) value)).run (platform, false))).run false).run before) =
      (wordPrepare decode allocation writer value plaintext).run (commitPlatform platform before) := by
  cases plaintext with
  | Single bytes => exact sealing_word_run decode writer value bytes platform before
  | Prefixed header application =>
      rw [prepare_dispatch_run]
      simp only [wordPrepare, StateT.run_bind, prepare_platform_run, map_bind, bind_map_left]
      apply bind_congr
      intro allocated
      cases allocated.1 with
      | fail error =>
          simp only [map_pure, StateT.run_bind, prepare_kind_run, StateT.run_pure, pure_bind,
            finishClient, Bool.not_false, Option.isSome_some, Bool.true_and, ite_true,
            Bool.false_eq_true, ite_false]
          rfl
      | div =>
          simp only [map_pure, StateT.run_bind, prepare_kind_run, StateT.run_pure, pure_bind,
            finishClient, Bool.not_false, Option.isSome_some, Bool.true_and, ite_true,
            Bool.false_eq_true, ite_false]
          rfl
      | ok reply =>
          cases reply with
          | none =>
              simp only [map_pure, StateT.run_bind, prepare_kind_run, StateT.run_pure, pure_bind,
                finishClient, Bool.not_false, Option.isSome_some, Bool.true_and, ite_true,
                Bool.false_eq_true, ite_false]
              rfl
          | some bytes =>
              rw [sealing_word_run]
              rfl

/-- The actual Initial.client invocation has this complete full-Word normal form for all original allocator and writer outcomes, without a caller syntax or bit condition. -/
theorem client_word_run (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) :
    (wordClient decode allocation writer value).run before =
      (wordPrepare decode allocation writer value
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context)).run before := by
  rw [word_client_run]
  unfold client
  rw [prepare_word_run]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordPrepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordPrepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.allocation_join_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.allocation_join_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.prepare_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.prepare_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordPrepare includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordSealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.allocation_join_run includes [
  BeaconcryptCore.Refinement.AdapterSealJoinBytesOverflow.shared_run,
  BeaconcryptCore.Refinement.AdapterSealJoinBytes.shared_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.prepare_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordPrepare excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
