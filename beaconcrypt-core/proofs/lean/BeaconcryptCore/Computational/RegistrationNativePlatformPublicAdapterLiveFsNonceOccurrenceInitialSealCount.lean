-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBirthAllowance

/-! The complete original Initial.wordClient spends only its same material's selected initial seal charge. Literal client normalization keeps fallible allocation, refusal, every writer outcome and full reached states; no caller syntax, size or callback certificate is supplied. Both physical record tables are retained through every callback and final bookkeeping; whole birth/lifetime/controller composition remains separate internal work. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem initial_bind_apply {X Y S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem initial_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem compiled_initial_writer_zero
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Initial.wordWriter writer request).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  unfold Initial.wordWriter
  simp only [StateT.run_bind, simulateQ_bind]
  refine isQueryBoundP_bind (n := 0) (m := 0)
    (compiled_platform_selected_seal_zero kdf world stop direction ordinal (writer request) before counter) ?_
  intro actual _supported
  simp only [recordKind, StateT.run, simulateQ_pure]
  exact isQueryBoundP_pure _ _ _

private theorem compiled_initial_from_write_zero
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) pending).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  unfold RegistrationNativePlatformServerRecord.fromWrite RegistrationNativePlatformServerRecord.continueWith
  cases pending.request with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok request =>
    dsimp only
    simp only [StateT.run_bind, simulateQ_bind]
    refine isQueryBoundP_bind (n := 0) (m := 0)
      (compiled_initial_writer_zero kdf world stop direction ordinal writer request before counter) ?_
    intro actual _supported
    exact isQueryBoundP_pure _ _ _

private theorem compiled_initial_record_writer_zero
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (record : CtxRomAuth.CtxRomRecord) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) value record).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  simp only [StateT.run_map, simulateQ_map, isQueryBoundP_map_iff]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none => exact isQueryBoundP_pure _ _ _
  | some encoded => exact compiled_initial_from_write_zero kdf world stop direction ordinal writer _ before counter

/-- The actual material seal retains all full states and costs exactly its hidden-versus-known initial allowance. -/
theorem compiled_initial_record_seal_bound (decode : AdaptiveCtxReceive.RawDecoder)
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRomAuth.CtxRecordContext)
    (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((recordSealWord decode material context plaintext).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (birthInitialCharge false material) := by
  unfold recordSealWord
  rw [world_work_run]
  simp only [simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
  cases material with
  | hidden nonce => exact compiled_record_seal_world_bound kdf world stop direction ordinal decode (.hidden nonce) context plaintext before.1.1.server.world.world counter
  | known actual => exact compiled_record_seal_world_bound kdf world stop direction ordinal decode (.known actual) context plaintext before.1.1.server.world.world counter

/-- Every actual seal/writer/refusal continuation stays within the SAME initial material charge. -/
theorem compiled_initial_word_sealing_bound (decode : AdaptiveCtxReceive.RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Initial.wordSealing decode writer value plaintext).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (birthInitialCharge false value.material) := by
  unfold Initial.wordSealing
  simp only [StateT.run_bind, simulateQ_bind]
  have bounded := compiled_initial_record_seal_bound kdf world stop direction ordinal decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) before counter
  refine isQueryBoundP_bind bounded (m := 0) ?_
  intro actual _supported
  cases actual.1.1 with
  | none => exact isQueryBoundP_pure _ _ _
  | some record =>
    simp only [StateT.run, initial_bind_apply, recordKind, pure_bind, initial_map_apply,
      simulateQ_map, isQueryBoundP_map_iff]
    exact compiled_initial_record_writer_zero kdf world stop direction ordinal writer value record _ actual.2

/-- The original allocation branches keep actual fail/div/None states and the SAME one initial seal on success. -/
theorem compiled_initial_word_prepare_bound (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Initial.wordPrepare decode allocation writer value plaintext).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (birthInitialCharge false value.material) := by
  cases plaintext with
  | Single bytes => exact compiled_initial_word_sealing_bound kdf world stop direction ordinal decode writer value bytes before counter
  | Prefixed header application =>
    unfold Initial.wordPrepare
    simp only [StateT.run_bind, simulateQ_bind]
    rw [← Nat.zero_add (birthInitialCharge false value.material)]
    refine isQueryBoundP_bind
      (compiled_platform_selected_seal_zero kdf world stop direction ordinal
        ((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run) before counter)
      (m := birthInitialCharge false value.material) ?_
    intro actual _supported
    cases actual.1.1 with
    | fail error =>
      simp only [StateT.run, initial_bind_apply, recordKind, pure_bind]
      exact isQueryBoundP_pure _ _ _
    | div =>
      simp only [StateT.run, initial_bind_apply, recordKind, pure_bind]
      exact isQueryBoundP_pure _ _ _
    | ok allocated =>
      cases allocated with
      | none =>
        simp only [StateT.run, initial_bind_apply, recordKind, pure_bind]
        exact isQueryBoundP_pure _ _ _
      | some bytes => exact compiled_initial_word_sealing_bound kdf world stop direction ordinal decode writer value bytes actual.1.2 actual.2

/-- The complete actual first-record client supplies its own fixed material charge, without a caller bit/size/source hypothesis. -/
theorem compiled_initial_client_bound (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Initial.wordClient decode allocation writer value).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (birthInitialCharge false value.material) := by
  rw [Initial.client_word_run]
  exact compiled_initial_word_prepare_bound kdf world stop direction ordinal decode allocation writer value _ before counter


private theorem initial_account_physical_frame (material : RawCtxSelectedMessageKey.Slot) (context : CtxRomAuth.CtxRecordContext)
    (work : OracleComp Known.Spec (Option CtxRomAuth.CtxRomRecord)) (seen : Bool)
    (before : State n source P KemSK) (result : (Option CtxRomAuth.CtxRomRecord × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.accountSeal material context work).run seen).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Initial.accountSeal, StateT.run_bind, StateT.run_lift, StateT.run_set,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at queried
  obtain ⟨lifted, queried, rfl⟩ := queried
  obtain ⟨reply, _, rfl⟩ := queried
  cases reply with
  | none => subst result; rfl
  | some record =>
    simp only [worldWork, StateT.run] at continued
    subst result
    rfl

private theorem initial_lift_physical_frame {A : Type} (work : OracleComp ServiceSpec A) (seen : Bool)
    (before : State n source P KemSK) (result : (A × Bool) × State n source P KemSK)
    (supported : result ∈ support (((StateT.lift (StateT.lift work : ServiceM n source P KemSK A) :
      Initial.QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A).run seen).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, ⟨reply, _, rfl⟩, rfl⟩ := supported
  rfl

private theorem initial_query_physical_frame (material : RawCtxSelectedMessageKey.Slot) (context : CtxRomAuth.CtxRecordContext)
    (query : Known.Spec.Domain) (seen : Bool) (before : State n source P KemSK)
    (result : (Known.Spec.Range query × Bool) × State n source P KemSK)
    (supported : result ∈ support (((Initial.queries material context query).run seen).run before)) :
    physicalTables result.2 = physicalTables before := by
  rcases query with query | ⟨key, decode, query⟩
  · rcases query with ((coin | (hash | input)) | raw)
    · exact initial_lift_physical_frame _ seen before result supported
    · exact initial_lift_physical_frame _ seen before result supported
    · exact initial_account_physical_frame material context _ seen before result supported
    · exact initial_lift_physical_frame _ seen before result supported
  · rcases query with ((coin | (hash | input)) | raw)
    · exact initial_lift_physical_frame _ seen before result supported
    · exact initial_lift_physical_frame _ seen before result supported
    · exact initial_account_physical_frame material context _ seen before result supported
    · exact initial_lift_physical_frame _ seen before result supported

private theorem initial_program_physical_frame {A : Type}
    (material : RawCtxSelectedMessageKey.Slot) (context : CtxRomAuth.CtxRecordContext)
    (work : OracleComp Known.Spec A) (seen : Bool) (before : State n source P KemSK)
    (result : (A × Bool) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Initial.queries material context) work).run seen).run before)) :
    physicalTables result.2 = physicalTables before := by
  induction work using OracleComp.inductionOn generalizing seen before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, nextSeen⟩, reached⟩, queried, continued⟩ := supported
    exact (ih reply nextSeen reached result continued).trans
      (initial_query_physical_frame material context query seen before ((reply, nextSeen), reached) queried)

/-- The actual first-record client keeps BOTH physical tables through all allocations, seals, writers and marker bookkeeping. -/
theorem initial_client_physical_frame (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (result : Initial.Result K × State n source P KemSK)
    (supported : result ∈ support ((Initial.wordClient decode allocation writer value).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Initial.wordClient, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have frame := initial_program_physical_frame value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _ false before actual queried
  have finished : physicalTables (Initial.finishClient actual.1 actual.2).2 = physicalTables actual.2 := by
    unfold Initial.finishClient
    split <;> split <;> rfl
  exact finished.trans frame

/-- The same compiled full first-record result retains BOTH physical tables; only the separate allocation counter is projected for support. -/
theorem compiled_initial_client_physical_frame (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (counter : Nat)
    (result : (Initial.Result K × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Initial.wordClient decode allocation writer value).run before))).run counter)) :
    physicalTables result.1.2 = physicalTables before :=
  initial_client_physical_frame decode allocation writer value before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- The SAME actual compiled first-record client retains its entire entering physical allowance. -/
theorem compiled_initial_client_allowance (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (counter : Nat)
    (result : (Initial.Result K × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Initial.wordClient decode allocation writer value).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world = recordAllowance direction ordinal before.1.1.server.world.world := by
  have frame := compiled_initial_client_physical_frame kdf world stop direction ordinal decode allocation writer value before counter result supported
  exact record_allowance_frame direction ordinal before.1.1.server.world.world result.1.2.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_record_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_record_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_sealing_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_sealing_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_prepare_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_prepare_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_record_seal_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_seal_world_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_sealing_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_record_seal_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_prepare_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_word_sealing_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.initial_client_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_initial_client_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_frame]
