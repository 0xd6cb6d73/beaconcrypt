-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerAllowance

/-! Actual owner receive preserves its sender allowance and makes no selected seal, including every public rejection and optional plaintext result. The full owner query law internally combines this with actual send payment, retaining same reached physical tables and all other state effects. -/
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
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}

private theorem owner_receive_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw storage).run past).run before))).run counter =
    if raw.isEmpty then pure (((RawCtxChainOwner.publish storage (storage.kernel, .None), past), before), counter)
    else match decode raw with
    | none => pure (((RawCtxChainOwner.publish storage (storage.kernel, .None), past), before), counter)
    | some frame => if RawCtxReceive.ValidFrame storage.expectedSender storage.associatedData frame then
        (fun actual => (((RawCtxChainOwner.publish storage actual.1.1.1, actual.1.1.2), actual.1.2), actual.2)) <$>
          (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
            (((Component.Records.receive storage.kernel frame.sequence
              ⟨raw, frame, storage.associatedData⟩).run past).run before))).run counter
      else pure (((RawCtxChainOwner.publish storage (storage.kernel, .None), past), before), counter) := by
  cases empty : raw.isEmpty with
  | true => simp only [RawCtxChainOwner.rawReceive, empty, ite_true, StateT.run_pure, simulateQ_pure]
  | false =>
    cases decoded : decode raw with
    | none => simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded,
        StateT.run_pure, simulateQ_pure]
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame storage.expectedSender storage.associatedData frame
      · simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded, valid,
          ite_true, Component.Records.ownerCalls, bind_pure_comp, simulateQ_map, StateT.run_map]
      · simp only [RawCtxChainOwner.rawReceive, empty, Bool.false_eq_true, ite_false, decoded, valid,
          StateT.run_pure, simulateQ_pure]

/-- Every literal compiled owner receive makes zero selected seal calls; other real operations remain intact. -/
theorem compiled_owner_receive_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw).run storage).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw storage).run past).run before))).run counter).IsQueryBoundP _ _
  cases empty : raw.isEmpty with
  | true =>
    rw [owner_receive_run]
    simp only [empty, ite_true]
    exact isQueryBoundP_pure _ _ _
  | false =>
    cases decoded : decode raw with
    | none =>
      rw [owner_receive_run]
      simp only [empty, Bool.false_eq_true, ite_false, decoded]
      exact isQueryBoundP_pure _ _ _
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame storage.expectedSender storage.associatedData frame
      · rw [owner_receive_run]
        simp only [empty, Bool.false_eq_true, ite_false, decoded, valid, ite_true, isQueryBoundP_map_iff]
        exact compiled_record_receive_zero kdf world stop direction ordinal storage.kernel _ _ past before counter
      · rw [owner_receive_run]
        simp only [empty, Bool.false_eq_true, ite_false, decoded, valid]
        exact isQueryBoundP_pure _ _ _

/-- The same whole compiled receive result preserves its original sender and physical tables, with all raw attempts retained. -/
theorem compiled_owner_receive_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((core.option.Option RawCtxWholeOwner.Decrypted × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw).run storage).run past).run before))).run counter)) :
    result.1.1.1.2.kernel.send_chain = storage.kernel.send_chain ∧
      physicalTables result.1.2 = physicalTables before := by
  change result ∈ support ((simulateQ Known.compiler
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((RawCtxChainOwner.rawReceive (Component.Records.ownerCalls reserve) decode raw storage).run past).run before))).run counter) at supported
  rw [owner_receive_run] at supported
  cases empty : raw.isEmpty with
  | true =>
    simp only [empty, ite_true, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | false =>
    cases decoded : decode raw with
    | none =>
      simp only [empty, Bool.false_eq_true, ite_false, decoded, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some frame =>
      by_cases valid : RawCtxReceive.ValidFrame storage.expectedSender storage.associatedData frame
      · simp only [empty, Bool.false_eq_true, ite_false, decoded, valid, ite_true, support_map] at supported
        obtain ⟨actual, reached, rfl⟩ := supported
        exact ⟨compiled_record_receive_sender kdf world stop direction ordinal storage.kernel _ _ past before counter actual reached,
          compiled_receive_physical_frame kdf world stop direction ordinal storage.kernel _ _ past before counter actual reached⟩
      · simp only [empty, Bool.false_eq_true, ite_false, decoded, valid, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact ⟨rfl, rfl⟩

/-- The original query constructor and stored owner determine the complete local selected seal charge. -/
noncomputable def ownerQueryCharge (direction : Direction) (ordinal : Nat) (sender : Std.U64)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (storage : Component.Records.RecordOwner Metadata) : Nat :=
  match query with
  | .inl plaintext => ownerSendCharge direction ordinal sender plaintext storage
  | .inr _ => 0

/-- The actual closed owner handler supplies the literal send/receive selected-query allowance internally. -/
theorem compiled_owner_query_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordOwner Metadata) (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((Component.Records.ownerHandler reserve sender decode query).run storage).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (ownerQueryCharge direction ordinal sender query storage) := by
  cases query with
  | inl plaintext => exact compiled_owner_send_bound kdf world stop direction ordinal reserve sender plaintext storage past before counter
  | inr raw => exact compiled_owner_receive_zero kdf world stop direction ordinal reserve decode raw storage past before counter

/-- Same-result charge/payment and physical-table retention hold for every actual owner query, not a supplied query-frame certificate. -/
theorem compiled_owner_query_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (storage : Component.Records.RecordOwner Metadata) (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((RawCtxMixedOwner.SourceSpec.Range query × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((Component.Records.ownerHandler reserve sender decode query).run storage).run past).run before))).run counter)) :
    ownerQueryCharge direction ordinal sender query storage +
      sendPotential direction ordinal result.1.1.1.2.kernel.send_chain ≤ sendPotential direction ordinal storage.kernel.send_chain ∧
      physicalTables result.1.2 = physicalTables before := by
  cases query with
  | inl plaintext => exact compiled_owner_send_paid kdf world stop direction ordinal reserve sender plaintext storage past before counter result supported
  | inr raw =>
    have actual := compiled_owner_receive_paid kdf world stop direction ordinal reserve decode raw storage past before counter result supported
    change 0 + sendPotential direction ordinal result.1.1.1.2.kernel.send_chain ≤ sendPotential direction ordinal storage.kernel.send_chain ∧ _
    rw [actual.1, Nat.zero_add]
    exact ⟨Nat.le_refl _, actual.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_receive_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_receive_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_receive_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_receive_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerQueryCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerQueryCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_paid

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_receive_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_zero]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_receive_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_sender]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerQueryCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerSendCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_query_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_paid]
