-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhysicalDispatch

/-! Actual public Beacon handles select their current physical owner, and current-only Native masks preserve the physical allowance. The original complete record queries internally supply selected charge and same-result payment, including absent public handles, refusal and every actual lower state effect. Startup/root-birth/lifetime and adaptive global accounting remain separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}

private theorem compiled_finish_native_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.finishNative work).run before))).run counter) =
    (fun result => ((result.1.1, ((maskNative result.1.2.1.1, result.1.2.1.2), result.1.2.2)), result.2)) <$>
      ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
        (work.run before))).run counter) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    ((fun result => (result.1, ((maskNative result.2.1.1, result.2.1.2), result.2.2))) <$> work.run before))).run counter) = _
  simp only [simulateQ_map, StateT.run_map]

private theorem record_allowance_mask (direction : Direction) (ordinal : Nat) (before : RecordState n) :
    recordAllowance direction ordinal (maskRecord before) = recordAllowance direction ordinal before := rfl

private theorem compiled_guard_finish_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.finishNative (Component.Records.guardedRecordWord reserve route decode query)).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordGuardCharge direction ordinal query before) := by
  rw [compiled_finish_native_run, isQueryBoundP_map_iff]
  exact compiled_record_guard_bound kdf world stop direction ordinal reserve route decode query before counter

private theorem compiled_guard_finish_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.finishNative (Component.Records.guardedRecordWord reserve route decode query)).run before))).run counter)) :
    recordGuardCharge direction ordinal query before + recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  rw [compiled_finish_native_run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact compiled_record_guard_paid kdf world stop direction ordinal reserve route decode query before counter actual actualSupported

/-- The current public handle selects exactly its stored physical owner after the original Get mask. -/
noncomputable def recordQueryCharge (direction : Direction) (ordinal : Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) : Nat :=
  match query with
  | .inl operation => recordGuardCharge direction ordinal (.inl operation) before
  | .inr (owner, operation) =>
    match before.1.1.beacons[owner]? with
    | none => 0
    | some selected => recordGuardCharge direction ordinal (.inr (selected.worldOwner, operation))
        ((maskNative before.1.1, before.1.2), before.2)

/-- Literal public routing and both original Native masks internally supply the selected-query charge. -/
theorem compiled_record_queries_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.recordQueries reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordQueryCharge direction ordinal query before) := by
  rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩)
  · exact compiled_guard_finish_bound kdf world stop direction ordinal reserve route decode (.inl (.inl input)) before counter
  · exact compiled_guard_finish_bound kdf world stop direction ordinal reserve route decode (.inl (.inr raw)) before counter
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind]
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found, recordQueryCharge]
      exact isQueryBoundP_pure _ _ _
    | some selected =>
      simp only [maskNative, found, recordQueryCharge]
      exact compiled_guard_finish_bound kdf world stop direction ordinal reserve route decode
        (.inr (selected.worldOwner, .inl plain)) ((maskNative before.1.1, before.1.2), before.2) counter
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind]
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found, recordQueryCharge]
      exact isQueryBoundP_pure _ _ _
    | some selected =>
      simp only [maskNative, found, recordQueryCharge]
      exact compiled_guard_finish_bound kdf world stop direction ordinal reserve route decode
        (.inr (selected.worldOwner, .inr raw)) ((maskNative before.1.1, before.1.2), before.2) counter

/-- The SAME actual routed result pays selected charge and all remaining physical allowance. -/
theorem compiled_record_queries_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.Records.recordQueries reserve route decode query).run before))).run counter)) :
    recordQueryCharge direction ordinal query before + recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩)
  · exact compiled_guard_finish_paid kdf world stop direction ordinal reserve route decode (.inl (.inl input)) before counter result supported
  · exact compiled_guard_finish_paid kdf world stop direction ordinal reserve route decode (.inl (.inr raw)) before counter result supported
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at supported
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found] at supported
      subst result
      simpa only [recordQueryCharge, found, Nat.zero_add, record_allowance_mask] using Nat.le_refl (recordAllowance direction ordinal before.1.1.server.world.world)
    | some selected =>
      simp only [maskNative, found] at supported
      simpa only [recordQueryCharge, found, maskNative, record_allowance_mask] using compiled_guard_finish_paid kdf world stop direction ordinal reserve route decode
        (.inr (selected.worldOwner, .inl plain)) ((maskNative before.1.1, before.1.2), before.2) counter result supported
  · simp only [Component.Records.recordQueries, StateT.run_bind, get_native_run, pure_bind] at supported
    cases found : before.1.1.beacons[owner]? with
    | none =>
      simp only [maskNative, found] at supported
      subst result
      simpa only [recordQueryCharge, found, Nat.zero_add, record_allowance_mask] using Nat.le_refl (recordAllowance direction ordinal before.1.1.server.world.world)
    | some selected =>
      simp only [maskNative, found] at supported
      simpa only [recordQueryCharge, found, maskNative, record_allowance_mask] using compiled_guard_finish_paid kdf world stop direction ordinal reserve route decode
        (.inr (selected.worldOwner, .inr raw)) ((maskNative before.1.1, before.1.2), before.2) counter result supported

/-- The actual public routing charge is paid from the current physical table even if public handles alias it. -/
theorem record_query_charge_le (direction : Direction) (ordinal : Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    recordQueryCharge direction ordinal query before ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  rcases query with (operation | ⟨owner, operation⟩)
  · exact record_guard_charge_le direction ordinal (.inl operation) before
  · cases found : before.1.1.beacons[owner]? with
    | none => simp only [recordQueryCharge, found]; exact Nat.zero_le _
    | some selected =>
      simpa only [recordQueryCharge, found, maskNative, record_allowance_mask] using record_guard_charge_le direction ordinal
        (.inr (selected.worldOwner, operation)) ((maskNative before.1.1, before.1.2), before.2)

/-- The complete original record query is bounded by the actual entering physical allowance without an alignment premise. -/
theorem compiled_record_queries_potential_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.recordQueries reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordAllowance direction ordinal before.1.1.server.world.world) :=
  (compiled_record_queries_bound kdf world stop direction ordinal reserve route decode query before counter).mono
    (record_query_charge_le direction ordinal query before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordQueryCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordQueryCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_query_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_query_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_potential_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordQueryCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordGuardCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_paid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_query_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_charge_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_potential_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_bound]
