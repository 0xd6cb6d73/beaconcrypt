-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureRecordReceiveLineage
/-! The original send driver retains the exact initial-receive lineage flag for every KDF and optional seal reply. The whole returned result, frames, charged state and compiler replay remain joint; no separate support or caller source certificate is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The original send start itself carries its actual entering kernel in either branch. -/
def recordSendStartClass {Context : Type} (start : RawCtxChainSend.Start ChainH ChainH Slot Context) : Bool :=
  match start with
  | .exhausted entry _ => initialReceiveLineage entry
  | .requested pending => initialReceiveLineage pending.entry

/-- Original send planning retains its exact entering receive-chain flag, including every exhausted or rejected control-plan branch. -/
theorem record_send_begin_initial_class {Context : Type} (entry : Kernel) (context : Context) :
    recordSendStartClass (RawCtxChainSend.normalBegin entry context) = initialReceiveLineage entry := by
  have observed := RawCtxChainSend.normalBegin_exact entry context
  unfold RawCtxChainSend.beginSend at observed
  rcases record_rust_bind_success _ _ _ observed with ⟨advanced, advancedOk, observed⟩
  cases sequenceEq : advanced.sequence with
  | none =>
    simp only [sequenceEq, Aeneas.Std.RustM.ok.injEq] at observed
    rw [← observed]
    rfl
  | some sequence =>
    simp only [sequenceEq] at observed
    rcases record_rust_bind_success _ _ _ observed with ⟨original, originalOk, observed⟩
    rcases record_rust_bind_success _ _ _ observed with ⟨equal, equalOk, observed⟩
    split at observed
    · rcases record_rust_bind_success _ _ _ observed with ⟨sequenceNow, sequenceNowOk, observed⟩
      split at observed
      all_goals
        simp only [Aeneas.Std.RustM.ok.injEq] at observed
        rw [← observed]
        rfl
    · simp only [Aeneas.Std.RustM.ok.injEq] at observed
      rw [← observed]
      rfl

/-- Every original finite send program returns the same entering receive-chain flag, for arbitrary replies to both of its original queries. -/
theorem record_send_program_initial_tag {Context Output : Type}
    (start : RawCtxChainSend.Start ChainH ChainH Slot Context) :
    (fun result => (initialReceiveLineage result.1, result)) <$>
      RawCtxChainSend.program (Output := Output) start =
    (fun result => (recordSendStartClass start, result)) <$>
      RawCtxChainSend.program (Output := Output) start := by
  cases start with
  | exhausted entry context => rfl
  | requested pending =>
    simp only [RawCtxChainSend.program, map_bind]
    rfl

/-- Actual original send execute computes its own plan and supplies its entering class internally. -/
theorem record_send_execute_initial_tag {Context Output : Type} (entry : Kernel) (context : Context) :
    (fun result => (initialReceiveLineage result.1, result)) <$>
      RawCtxChainSend.execute (Output := Output) entry context =
    (fun result => (initialReceiveLineage entry, result)) <$>
      RawCtxChainSend.execute (Output := Output) entry context := by
  simpa only [RawCtxChainSend.execute, record_send_begin_initial_class] using
    record_send_program_initial_tag (Output := Output) (RawCtxChainSend.normalBegin entry context)

/-- The kept send uses those same original queries and retains the class jointly with the full result, attempted frames and reached state. -/
theorem record_erased_send_initial_tag (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) :
    (fun result => (initialReceiveLineage result.1.1.1, result)) <$>
      (((erasedRecordSend decode reserve entry context).run frames).run before) =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (((erasedRecordSend decode reserve entry context).run frames).run before) := by
  have law := record_send_execute_initial_tag (Output := RawCtxSourceSend.Encrypted) entry context
  have mapped := congrArg (fun work => StateT.run (StateT.run
    (simulateQ (erasedRecordSendLabels (source := source) decode reserve) work) frames) before) law
  have reassociated := congrArg (fun work =>
    (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$> work) mapped
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, erasedRecordSend] using reassociated

/-- Actual cell/known compilers preserve the SAME full send result and replay while carrying its exact entering receive-chain flag. -/
theorem record_erased_send_compiled_initial_tag {Kept R : Type} (keep : Pqxdh.Bytes → Kept)
    (reduction : QueryImpl (ErasedKnownSpec Kept) (StateT R ProbComp))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (direction : Direction) (position : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (frames : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : SlotViewType n source P KemSK) (replay : R) :
    (fun result => (initialReceiveLineage result.1.1.1.1, result)) <$>
      (simulateQ reduction (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordSend decode reserve entry context).run frames).run before)))).run replay =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (simulateQ reduction (simulateQ (retainedKnownQuery keep)
        (simulateQ (evaluateCells kdf world stop direction position)
          (((erasedRecordSend decode reserve entry context).run frames).run before)))).run replay := by
  have law := record_erased_send_initial_tag decode reserve entry context frames before
  have mapped := congrArg (fun work => StateT.run (simulateQ reduction
    (simulateQ (retainedKnownQuery keep)
      (simulateQ (evaluateCells kdf world stop direction position) work))) replay) law
  have reassociated := congrArg (fun work =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$> work) mapped
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using reassociated

/-- The actual complete original send retains its initial-receive lineage flag jointly with optional ciphertext, every attempted frame, full charged state and compiler replay. -/
theorem record_send_compiled_initial_tag {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) :
    (fun result => (initialReceiveLineage result.1.1.1.1, result)) <$>
      (
      Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (receiveView keep))) <$>
        (simulateQ (randomKnownReduction decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.send decode reserve entry context).run past).run before))).run (next, replay)
      ) =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (
      (simulateQ (erasedKnownReduction keep decode crypto)
        (simulateQ (retainedKnownQuery keep)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before))))).run
        (next, replay.1, receiveView keep replay.2)
      ) := by
  rw [record_send_compiled keep direction position fits decode crypto kdf world stop reserve entry
    context past before next replay]
  exact record_erased_send_compiled_initial_tag keep (erasedKnownReduction keep decode crypto)
    kdf world stop direction position decode reserve entry context past (slotView direction position before)
    (next, replay.1, receiveView keep replay.2)

/-- The actual complete original send retains its initial-receive lineage flag jointly with optional ciphertext, every attempted frame, full charged state and compiler replay. -/
theorem record_send_compiled_stamped_initial_tag {Kept C : Type} (keep : Pqxdh.Bytes → Kept)
    (stamp : AdaptiveCtxDynamicKnownKeys.Spec.Domain → C → C) (respects : ClassDependent stamp)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (stop : Direction → Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (next : Nat)
    (replay : C × (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) :
    (fun result => (initialReceiveLineage result.1.1.1.1, result)) <$>
      (
      Prod.map (Prod.map id (slotView direction position)) (Prod.map id (Prod.map id (Prod.map id (receiveView keep)))) <$>
        (simulateQ (stampedKnownReduction stamp decode crypto)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((Records.send decode reserve entry context).run past).run before))).run (next, replay)
      ) =
    (fun result => (initialReceiveLineage entry, result)) <$>
      (
      (simulateQ (erasedStampedKnownReduction keep stamp decode crypto)
        (simulateQ (retainedKnownQuery keep)
          (simulateQ (evaluateCells kdf world stop direction position)
            (((erasedRecordSend (source := source) decode reserve entry context).run past).run (slotView direction position before))))).run
        (next, replay.1, replay.2.1, receiveView keep replay.2.2)
      ) := by
  rw [record_send_compiled_stamped keep stamp respects direction position fits decode crypto kdf world
    stop reserve entry context past before next replay]
  exact record_erased_send_compiled_initial_tag keep (erasedStampedKnownReduction keep stamp decode crypto)
    kdf world stop direction position decode reserve entry context past (slotView direction position before)
    (next, replay.1, replay.2.1, receiveView keep replay.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendStartClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendStartClass
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_begin_initial_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_begin_initial_class
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_execute_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_execute_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_initial_tag
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped_initial_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped_initial_tag


#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordSendStartClass includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initialReceiveLineage]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_begin_initial_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_rust_bind_success]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_initial_tag includes [
  RawCtxChainSend.ready]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_execute_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_begin_initial_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_program_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_execute_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_initial_tag]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped_initial_tag includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_erased_send_compiled_initial_tag,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_send_compiled_stamped]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
