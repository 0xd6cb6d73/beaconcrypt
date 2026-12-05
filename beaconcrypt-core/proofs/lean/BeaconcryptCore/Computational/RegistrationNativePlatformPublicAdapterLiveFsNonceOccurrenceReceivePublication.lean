-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRawSealCount

/-! Actual cached receive publication updates only its original receive storage/control and therefore retains its sender chain. The no-plaintext finish branch returns the original whole kernel, and the public exact normalizer law supplies its original raw result internally. Every RustM branch remains literal; the public exact slot-window law is applied only after the actual branch discharges its bound, and no final caller frame is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- Every actual successful cached publication retains the SAME original sender chain. -/
theorem cached_receive_sender {Send Receive Material : Type}
    (entry : RefinedRatchet Send Receive Material) (prepared : PreparedCachedReceive)
    (after : RefinedRatchet Send Receive Material)
    (published : publish_cached_receive entry prepared = ok after) :
    after.send_chain = entry.send_chain := by
  by_cases targetBound : prepared.target_slot.val < 50
  · by_cases lastBound : prepared.last_slot.val < 50
    · obtain ⟨actual, actualEq, _, chainEq, _⟩ :=
        publish_cached_receive_exact entry prepared targetBound lastBound
      cases RustM.ok.inj (actualEq.symm.trans published)
      exact chainEq
    · have first : ¬UScalar.cast UScalarTy.Usize prepared.target_slot ≥ UScalar.cast UScalarTy.Usize 50#u64 := by scalar_tac
      have second : UScalar.cast UScalarTy.Usize prepared.last_slot ≥ UScalar.cast UScalarTy.Usize 50#u64 := by scalar_tac
      simp only [publish_cached_receive, lift, control.capacity_eq_ok, bind_tc_ok, first, second, ↓reduceIte] at published
      cases RustM.ok.inj published
      rfl
  · have first : UScalar.cast UScalarTy.Usize prepared.target_slot ≥ UScalar.cast UScalarTy.Usize 50#u64 := by scalar_tac
    simp only [publish_cached_receive, lift, control.capacity_eq_ok, bind_tc_ok, first, ↓reduceIte] at published
    cases RustM.ok.inj published
    rfl

/-- Future publication retains the sender chain, with its bounded-window condition discharged by the original branch. -/
theorem future_receive_sender {Send Receive Material : Type}
    (entry : RefinedRatchet Send Receive Material) (prepared : PendingReceive Receive Material)
    (after : RefinedRatchet Send Receive Material)
    (published : publish_future_receive entry prepared = ok after) :
    after.send_chain = entry.send_chain := by
  by_cases bound : prepared.first_slot.val + prepared.skipped.val ≤ 50
  · by_cases zero : prepared.evicted.val = 0
    · obtain ⟨actual, actualEq, _, chainEq, _⟩ := publish_future_receive_exact entry prepared bound zero
      cases RustM.ok.inj (actualEq.symm.trans published)
      exact chainEq
    · obtain ⟨available, availableEq, availableVal⟩ := control.uscalar_sub_eq_ok
        (UScalar.cast UScalarTy.Usize 50#u64) (UScalar.cast UScalarTy.Usize prepared.first_slot) (by scalar_tac)
      obtain ⟨found, foundEq⟩ := control.evict_oldest_receive_keys_ok entry.control prepared.evicted
      have rollback : publish_future_receive entry prepared = ok entry → after.send_chain = entry.send_chain := by
        intro rolled
        cases RustM.ok.inj (published.symm.trans rolled)
        rfl
      cases found with
      | none =>
        apply rollback
        simp only [publish_future_receive, lift, control.capacity_eq_ok, bind_tc_ok,
          ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.first_slot >
            UScalar.cast UScalarTy.Usize 50#u64), availableEq,
          ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.skipped > available),
          ite_eq_left (by scalar_tac : prepared.evicted > 0#u8), foundEq]
      | some eviction =>
        by_cases kept : prepared.first_slot = eviction.kept
        · have bounded : entry.control.Wf := by
            by_contra large
            rw [control.evict_oldest_receive_keys_of_over_capacity _ _
              (by simpa only [control.RatchetState.Wf, control.SequenceCache.Wf, not_le] using large)] at foundEq
            cases foundEq
          obtain ⟨-, -, -, -, -, sources, distinct⟩ :=
            RawCtxEvictionWindow.evict_sublist _ _ eviction bounded foundEq
          obtain ⟨actual, actualEq, _, chainEq, _⟩ := publish_future_receive_evicting_exact
            entry prepared eviction bound (by omega) foundEq kept sources distinct
          cases RustM.ok.inj (actualEq.symm.trans published)
          exact chainEq
        · apply rollback
          simp only [publish_future_receive, lift, control.capacity_eq_ok, bind_tc_ok,
            ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.first_slot >
              UScalar.cast UScalarTy.Usize 50#u64), availableEq,
            ite_eq_right (by scalar_tac : ¬UScalar.cast UScalarTy.Usize prepared.skipped > available),
            ite_eq_left (by scalar_tac : prepared.evicted > 0#u8), foundEq,
            ite_eq_right (fun same : eviction.kept = prepared.first_slot => kept same.symm)]
  · simp only [publish_future_receive, lift, control.capacity_eq_ok, bind_tc_ok] at published
    by_cases firstBound : 50 < prepared.first_slot.val
    · rw [ite_eq_left (by scalar_tac)] at published
      cases RustM.ok.inj published
      rfl
    · rw [ite_eq_right (by scalar_tac)] at published
      obtain ⟨available, availableEq, availableVal⟩ := control.uscalar_sub_eq_ok
        (UScalar.cast UScalarTy.Usize 50#u64) (UScalar.cast UScalarTy.Usize prepared.first_slot) (by scalar_tac)
      simp only [availableEq, bind_tc_ok,
        ite_eq_left (by scalar_tac : UScalar.cast UScalarTy.Usize prepared.skipped > available)] at published
      cases RustM.ok.inj published
      rfl

/-- The actual total receive-finish normalizer returns the whole entering kernel on None. -/
theorem normal_receive_finish_none {Send Receive Material Context Plaintext : Type}
    (opening : RawCtxInterpretedOpening.Opening Send Receive Material Context) :
    RawCtxChainReceive.normalFinish opening (core.option.Option.None : core.option.Option Plaintext) =
      (opening.entry, core.option.Option.None) := by
  have actual := RawCtxChainReceive.normalFinish_exact opening (core.option.Option.None : core.option.Option Plaintext)
  simpa [RawCtxInterpretedOpening.finish] using actual.symm

/-- Every actual total finish retains the original sender, for both publication forms and every optional plaintext. -/
theorem normal_receive_finish_sender {Send Receive Material Context Plaintext : Type}
    (opening : RawCtxInterpretedOpening.Opening Send Receive Material Context)
    (reply : core.option.Option Plaintext) :
    (RawCtxChainReceive.normalFinish opening reply).1.send_chain = opening.entry.send_chain := by
  have actual := RawCtxChainReceive.normalFinish_exact opening reply
  cases reply with
  | none =>
    simp only [RawCtxInterpretedOpening.finish] at actual
    rw [← congrArg Prod.fst (RustM.ok.inj actual)]
  | some value =>
    simp only [RawCtxInterpretedOpening.finish] at actual
    cases prepared : opening.prepared with
    | PreparedReceiveCachedCase cached =>
      simp only [prepared] at actual
      cases published : publish_cached_receive opening.entry cached with
      | ok after =>
        simp only [published, bind_tc_ok] at actual
        rw [← congrArg Prod.fst (RustM.ok.inj actual)]
        exact cached_receive_sender opening.entry cached after published
      | fail error => simp [published] at actual
      | div => simp [published] at actual
    | PreparedReceiveFutureCase future =>
      simp only [prepared] at actual
      cases published : publish_future_receive opening.entry future with
      | ok after =>
        simp only [published, bind_tc_ok] at actual
        rw [← congrArg Prod.fst (RustM.ok.inj actual)]
        exact future_receive_sender opening.entry future after published
      | fail error => simp [published] at actual
      | div => simp [published] at actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cached_receive_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cached_receive_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.future_receive_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.future_receive_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_sender

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cached_receive_sender includes [beaconcrypt_core.ratchet.refined.publish_cached_receive_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.future_receive_sender includes [beaconcrypt_core.ratchet.refined.publish_future_receive_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_none includes [BeaconcryptCore.Computational.RawCtxChainReceive.normalFinish_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cached_receive_sender, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.future_receive_sender]
