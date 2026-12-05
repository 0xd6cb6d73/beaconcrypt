-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconHash

/-! The actual sequence-one Future pending object retains both directional chain carriers and the same material. Optional None completion has the original abort and rollback behavior, while every present reply uses the unchanged source plaintext/key-id/binding admission. These pure carrier and callback-getter equations supply the local original commitment composition; they do not query a secret evaluator or assume successful opening. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open CtxRomAuth AdaptiveCtxReceive

/-- The actual Future constructor commutes with arbitrary material interpretation while keeping both opaque chains distinct. -/
theorem first_opening_map {Send Receive Material Value Context : Type} (change : Material → Value)
    (send : Send) (receive next : Receive) (material : Material) (context : Context) :
    RawCtxInterpretedOpening.mapOpening change
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) =
      PqxdhServerAuthBeaconFirstOpening.opening send receive next (change material) context := by
  rfl

/-- The actual sequence-one Future getters return its original sequence and exact supplied Slot, without any byte classification. -/
theorem first_opening_getters
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext) :
    RawCtxInterpretedOpening.sequence (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) =
      .ok 1#u64 ∧
    RawCtxInterpretedOpening.material (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) =
      .ok (.Some material) := by
  exact ⟨rfl, rfl⟩

/-- Absent plaintext retains the original abort/rollback result for every actual pending object, without asserting which internal failure caused None. -/
theorem completed_none (agreement : agreement.BeaconAgreement) (pending : Pending) :
    completed agreement pending .None =
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected agreement := by
  rfl

/-- Complete optional sequence-one admission restores the original native material source, retaining every successful, aborted and Rust result. -/
theorem first_completed_source (key : CtxKey) (agreement : agreement.BeaconAgreement)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (context : record.OpenFrameContext)
    (reply : core.option.Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next
        (RawCtxSelectedMessageKey.interpret key material) context) reply =
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome (mapCompleted (projectKernel key))
        (completed agreement (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) reply) := by
  rw [← first_opening_map]
  exact completed_source key agreement _ reply

/-- The actual native Future request has the exact material arrays and retained context, independent of both unread chain interpretations. -/
theorem first_native_request (agreement : agreement.BeaconAgreement)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RatchetMaterial) (context : record.OpenFrameContext) :
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.native
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused) agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)).request =
      .ok (.Some ⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩) := by
  rfl

/-- Actual first native opening None returns the original abort, keeping the same rollback semantics as the Slot completion. -/
theorem first_native_finish_none (agreement : agreement.BeaconAgreement)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RatchetMaterial) (context : record.OpenFrameContext) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) .None =
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.rejected agreement := by
  rfl

/-- The actual admitted native Future branch issues its single original opening request and retains every optional completion result. -/
theorem first_native_program (agreement : agreement.BeaconAgreement)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RatchetMaterial) (context : record.OpenFrameContext) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) =
      (fun reply => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) reply) <$>
        (RegistrationRecordPrimitives.Spec.query
          (.openAead ⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program, first_native_request,
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.continueWith]
  rfl

/-- The actual interpreted native Future suffix retains every owner, local metadata field, observation and persistent Word on its pure opening callback. -/
theorem first_native_program_run {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (agreement : agreement.BeaconAgreement)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RatchetMaterial) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH setup wire)
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context))).run owners).run environment).run before) =
      pure (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)
        (RegistrationAuthenticationShared.openedBytes (RawCtxSourceOpen.baseOpen setup.source.crypto
          (RegistrationRecordPrimitives.openInput
            ⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩))), owners),
        { environment with recordRequests := environment.recordRequests ++ [.openAead] }), before) := by
  have opened := beacon_open_run (n := n) (source := source) (P := P) setup wire
    (⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩ : record.AeadRequest)
    owners environment before
  dsimp only [StateT.run] at opened
  rw [first_native_program]
  simp only [OracleComp.liftM_map, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  simp only [StateT.run, opened, map_pure]

/-- The actual Future transcript builder supplies exactly the compound opening hash address at the same interpreted source key. -/
theorem first_transcript_source (key : CtxKey)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RawCtxSelectedMessageKey.Slot) (payload : Slice U8) (context : record.OpenFrameContext) :
    ∃ transcript,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingTranscriptH
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next
          (RawCtxSelectedMessageKey.interpret key material) context)
        (RawCtxSelectedMessageKey.interpret key material) = .ok transcript ∧
      absBytes transcript.bytes = (payloadAddress material 1#u64 context key).2 := by
  let input := RawCtxInterpretedArguments.toOpenInput
    (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key)
      (payloadInput material 1#u64 payload context))
  obtain ⟨transcript, built, same⟩ := RawCtxSourceOpen.hashInput_extracted input
    (RawCtxNativeFramePrelude.contextSlices context) context.associated_data context.tag rfl rfl
  refine ⟨transcript, ?_, same.trans (payload_address_source key material 1#u64 payload context)⟩
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.openingTranscriptH,
    PqxdhServerAuthBeaconFirstOpening.opening, RawCtxInterpretedOpening.sequence,
    PqxdhServerAuthBeaconFirstOpening.targetPending, bind_tc_ok, input, payloadInput, payloadContext,
    RawCtxInterpretedArguments.mapInput, RawCtxInterpretedArguments.toOpenInput] using built

/-- The complete original native Future commitment suffix preserves its one charged masked hash, exact conditional pre-call marker and all reached states on every optional outcome. -/
theorem first_commitment_run {n : Nat} {source : RegistrationNativeMldsa.Source} {I P KemSK : Type}
    {base : OracleSpec I} (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (agreement : agreement.BeaconAgreement)
    (send receive next : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (material : RatchetMaterial) (context : record.OpenFrameContext) (transcript : commitment.CommitmentTranscript)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH setup wire)
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) transcript)).run owners).run environment).run before) =
      (fun result => (((RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)
        (if result.1.toList = absBytes context.commitment then
          RegistrationAuthenticationShared.openedBytes (RawCtxSourceOpen.baseOpen setup.source.crypto
            (RegistrationRecordPrimitives.openInput
              ⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩)) else .None), owners),
        { environment with recordRequests := environment.recordRequests ++ [.hash] ++
          (if result.1.toList = absBytes context.commitment then [.openAead] else []) }), result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.liftObservedH
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH
                (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes
                  (.Single (Std.Array.to_slice transcript.bytes))))))))).run before := by
  have hashed := beacon_hash_run (n := n) (source := source) (P := P) setup wire transcript owners environment before
  dsimp only [StateT.run] at hashed
  simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [StateT.run, hashed, bind_map_left]
  rw [← bind_pure_comp]
  apply bind_congr
  intro result
  have sameContext : (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context).context = context := rfl
  simp only [sameContext, RegistrationBeaconRecordExecutor.commitmentMatches,
    RegistrationAuthenticationShared.digest_array_bytes, decide_eq_true_eq]
  by_cases matched : result.1.toList = absBytes context.commitment
  · simp only [matched, ite_true]
    have opened := first_native_program_run (n := n) (source := source) (P := P) setup wire agreement
      send receive next material context owners
      { environment with recordRequests := environment.recordRequests ++ [.hash] } result.2
    dsimp only [StateT.run] at opened
    exact opened
  · simp only [matched, ite_false, simulateQ_pure, first_native_finish_none, List.append_nil]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_getters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_getters
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_none
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_completed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_completed_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_finish_none
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_transcript_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_transcript_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_commitment_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_commitment_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_map includes [
  BeaconcryptCore.Computational.PqxdhServerAuthBeaconFirstOpening.opening,
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.mapOpening]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_getters includes [
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.sequence,
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.material]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_none includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_completed_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_opening_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_request]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_open_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_transcript_source includes [
  BeaconcryptCore.Computational.RawCtxSourceOpen.hashInput_extracted,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.payload_address_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_commitment_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.beacon_hash_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_program_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_native_finish_none]
