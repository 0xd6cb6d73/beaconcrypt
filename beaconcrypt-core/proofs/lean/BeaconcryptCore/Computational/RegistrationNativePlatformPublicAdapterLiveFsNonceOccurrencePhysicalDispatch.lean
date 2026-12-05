-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerPublication

/-! Literal four-way physical record dispatch and the original frame-size refusal guard inherit actual selected seal charge and same-result physical allowance payment. Every refusal/optional reply and current-state publication remains original; masks, adaptive source composition and global root-birth/lifetime are still separate internal obligations. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual public query selects its original physical role and local stored charge. -/
noncomputable def recordWorldCharge (direction : Direction) (ordinal : Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) : Nat :=
  match query with
  | .inl operation => serverStepCharge direction ordinal operation before
  | .inr (owner, operation) => beaconStepCharge direction ordinal owner operation before

/-- All four actual physical dispatch cases supply their selected query charge internally. -/
theorem compiled_record_world_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.recordWorldQuery reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordWorldCharge direction ordinal query before) := by
  rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩)
  · exact compiled_server_step_bound kdf world stop direction ordinal reserve route decode (.inl input) before counter
  · exact compiled_server_step_bound kdf world stop direction ordinal reserve route decode (.inr raw) before counter
  · exact compiled_beacon_step_bound kdf world stop direction ordinal reserve decode owner (.inl plain) before counter
  · exact compiled_beacon_step_bound kdf world stop direction ordinal reserve decode owner (.inr raw) before counter

/-- The SAME actual four-way result pays charge and its reached physical allowance. -/
theorem compiled_record_world_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.Records.recordWorldQuery reserve route decode query).run before))).run counter)) :
    recordWorldCharge direction ordinal query before + recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩)
  · exact compiled_server_step_paid kdf world stop direction ordinal reserve route decode (.inl input) before counter result supported
  · exact compiled_server_step_paid kdf world stop direction ordinal reserve route decode (.inr raw) before counter result supported
  · exact compiled_beacon_step_paid kdf world stop direction ordinal reserve decode owner (.inl plain) before counter result supported
  · exact compiled_beacon_step_paid kdf world stop direction ordinal reserve decode owner (.inr raw) before counter result supported

/-- The actual four-way dispatch charge is part of the complete entering physical allowance. -/
theorem record_world_charge_le (direction : Direction) (ordinal : Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    recordWorldCharge direction ordinal query before ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩)
  · exact server_step_charge_le direction ordinal (.inl input) before
  · exact server_step_charge_le direction ordinal (.inr raw) before
  · exact beacon_step_charge_le direction ordinal owner (.inl plain) before
  · exact beacon_step_charge_le direction ordinal owner (.inr raw) before

/-- The original public frame-size refusal precedes the same physical role lookup, exactly as runtime. -/
noncomputable def recordGuardCharge (direction : Direction) (ordinal : Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) : Nat :=
  match CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
      (Component.Records.recordShell before.1.1.server.world.world) with
  | some _ => 0
  | none => recordWorldCharge direction ordinal query before

/-- Actual public refusal returns its original pure reply; otherwise the SAME physical dispatch supplies its charge. -/
theorem compiled_record_guard_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.guardedRecordWord reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordGuardCharge direction ordinal query before) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (Component.Records.guardedRecordWord reserve route decode query before))).run counter).IsQueryBoundP _ _
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (Component.Records.recordShell before.1.1.server.world.world) with
  | some reply =>
    simp only [Component.Records.guardedRecordWord, refused, simulateQ_pure, StateT.run_pure, recordGuardCharge]
    exact isQueryBoundP_pure _ _ _
  | none =>
    simp only [Component.Records.guardedRecordWord, refused, recordGuardCharge]
    exact compiled_record_world_bound kdf world stop direction ordinal reserve route decode query before counter

/-- SAME actual guarded result pays selected charge plus its reached physical allowance, with every original refusal intact. -/
theorem compiled_record_guard_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.Records.guardedRecordWord reserve route decode query).run before))).run counter)) :
    recordGuardCharge direction ordinal query before + recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  change result ∈ support ((simulateQ Known.compiler
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      (Component.Records.guardedRecordWord reserve route decode query before))).run counter) at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (Component.Records.recordShell before.1.1.server.world.world) with
  | some reply =>
    simp only [Component.Records.guardedRecordWord, refused, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    simpa only [recordGuardCharge, refused, Nat.zero_add] using Nat.le_refl (recordAllowance direction ordinal before.1.1.server.world.world)
  | none =>
    simp only [Component.Records.guardedRecordWord, refused] at supported
    simpa only [recordGuardCharge, refused] using
      compiled_record_world_paid kdf world stop direction ordinal reserve route decode query before counter result supported

/-- Public refusal either spends zero or retains the same entering physical allowance cap. -/
theorem record_guard_charge_le (direction : Direction) (ordinal : Nat)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    recordGuardCharge direction ordinal query before ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query))
    (Component.Records.recordShell before.1.1.server.world.world) with
  | some reply =>
    simp only [recordGuardCharge, refused]
    exact Nat.zero_le _
  | none =>
    simp only [recordGuardCharge, refused]
    exact record_world_charge_le direction ordinal query before

/-- Whole original guarded physical work inherits its actual entering allowance without a caller size or frame promise. -/
theorem compiled_record_guard_potential_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.guardedRecordWord reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordAllowance direction ordinal before.1.1.server.world.world) :=
  (compiled_record_guard_bound kdf world stop direction ordinal reserve route decode query before counter).mono
    (record_guard_charge_le direction ordinal query before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordWorldCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordWorldCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordGuardCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordGuardCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_potential_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordWorldCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverStepCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_paid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_charge_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordGuardCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordWorldCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_world_paid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_guard_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_charge_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_potential_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_guard_bound]
