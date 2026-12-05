-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsAccept

/-! Build's first-record leaves retain the actual typed sealing call, allocator/writer outcomes and changing Word. Pure accounting is query-free; the original first writer is query-free for CTX resources. No selected nonce or plaintext admission is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}

private theorem build_bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem build_map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Original accounting changes the actual record markers while making no query. -/
theorem build_marker_class (kind : QueryClass) (effect : RegistrationWorldAgreement.RecordCall) (initial : Bool)
    (before : State n source P KemSK) :
    ((recordKind effect initial).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  exact isQueryBoundP_pure _ _ _

/-- The original entered writer retains its full mutable platform state and write marker at zero CTX cost. -/
theorem build_word_writer_class (kind : QueryClass)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (request : record_effects.RecordWriteRequest) (before : State n source P KemSK) :
    ((Initial.wordWriter writer request).run before).IsQueryBoundP (servicePredicate kind) 0 := by
  unfold Initial.wordWriter
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 0) (m := 0) (platform_class_bound kind (writer request) before) ?_
  intro actual _supported
  simp only [recordKind, StateT.run, pure_bind]
  exact isQueryBoundP_pure _ _ _

private theorem initial_from_write_class (kind : QueryClass)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (before : State n source P KemSK) :
    ((RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) pending).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold RegistrationNativePlatformServerRecord.fromWrite RegistrationNativePlatformServerRecord.continueWith
  cases pending.request with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok request =>
    dsimp only
    simp only [StateT.run_bind]
    refine isQueryBoundP_bind (n := 0) (m := 0) (build_word_writer_class kind writer request before) ?_
    intro actual _supported
    exact isQueryBoundP_pure _ _ _


/-- Original post-record encoding calls the same actual writer and retains every result without a CTX request. -/
theorem build_record_writer_class (kind : QueryClass)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (record : CtxRomRecord) (before : State n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) value record).run before).IsQueryBoundP
      (servicePredicate kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  simp only [StateT.run_map, isQueryBoundP_map_iff]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  cases RegistrationRecordPrimitives.sealedBytes (some (record.body, record.tag)) with
  | none => exact isQueryBoundP_pure _ _ _
  | some encoded => exact initial_from_write_class kind writer _ before

/-- Every actual first sealing call keeps BOTH material cases and original marker/writer outcomes, with its exact typed-seal class allowance. -/
theorem build_word_sealing_class (kind : QueryClass) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : State n source P KemSK) :
    ((Initial.wordSealing decode writer value plaintext).run before).IsQueryBoundP (servicePredicate kind)
      (sealingCost kind value.material) := by
  unfold Initial.wordSealing
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := sealingCost kind value.material) (m := 0)
    (record_seal_word_class kind decode value.material _ _ before) ?_
  intro actual _supported
  cases actual.1 with
  | none => exact isQueryBoundP_pure _ _ _
  | some record =>
    simp only [StateT.run, build_bind_apply, recordKind, pure_bind, build_map_apply, isQueryBoundP_map_iff]
    exact build_record_writer_class kind writer value record _

/-- The exact typed seal submits at most the original slice bytes; native lenses retain the complete actual state. -/
theorem build_record_seal_fits (decode : RawDecoder) (material : Slot) (context : CtxRecordContext)
    (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((recordSealWord decode material context plaintext).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ plaintext.length) := by
  simpa only [recordSealWord, worldWork, nativeWork, recordSealWorld, StateT.run, bind_pure_comp,
    AllQueriesSatisfy, isQueryBound_map_iff] using material_seal_service_fits decode material context plaintext

/-- Every actual first-record writer continuation retains the same submitted byte footprint, including refusal and callback failure. -/
theorem build_word_sealing_fits (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : State n source P KemSK) :
    ((Initial.wordSealing decode writer value plaintext).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ (TranscriptAuthParts.absSlice plaintext).length) := by
  unfold Initial.wordSealing
  simp only [StateT.run_bind]
  apply allQueriesSatisfy_bind
  · exact build_record_seal_fits decode value.material _ _ before
  · intro actual
    cases actual.1 with
    | none => trivial
    | some record =>
      simp only [StateT.run, build_bind_apply, recordKind, pure_bind, build_map_apply, AllQueriesSatisfy, isQueryBound_map_iff]
      exact no_seals_plaintext_fits _ _ (build_record_writer_class .seal writer value record _)

/-- Original single/prefixed allocation branches retain their real state and refusal results before the same one typed seal. -/
theorem build_word_prepare_class (kind : QueryClass) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) (before : State n source P KemSK) :
    ((Initial.wordPrepare decode allocation writer value plaintext).run before).IsQueryBoundP (servicePredicate kind)
      (sealingCost kind value.material) := by
  cases plaintext with
  | Single bytes => exact build_word_sealing_class kind decode writer value bytes before
  | Prefixed header application =>
    unfold Initial.wordPrepare
    simp only [StateT.run_bind]
    have zeroAdd : 0 + sealingCost kind value.material = sealingCost kind value.material := Nat.zero_add _
    rw [← zeroAdd]
    refine isQueryBoundP_bind (n := 0) (m := sealingCost kind value.material)
      (platform_class_bound kind _ before) ?_
    intro actual _supported
    cases actual.1 with
    | fail error =>
      simp only [StateT.run]
      exact isQueryBoundP_pure _ _ _
    | div =>
      simp only [StateT.run]
      exact isQueryBoundP_pure _ _ _
    | ok allocated =>
      cases allocated with
      | none =>
        simp only [StateT.run]
        exact isQueryBoundP_pure _ _ _
      | some bytes => exact build_word_sealing_class kind decode writer value bytes actual.2

/-- The actual submitted slice footprint is its mapped underlying list, bounded structurally on either Usize width. -/
theorem build_slice_length (bytes : Slice U8) : (TranscriptAuthParts.absSlice bytes).length ≤ Usize.max := by
  simpa only [TranscriptAuthParts.absSlice, List.length_map] using Slice.length_ineq bytes

/-- The actual first sealing path satisfies the public Usize byte cap without a caller size hypothesis. -/
theorem build_word_sealing_cap (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : State n source P KemSK) :
    ((Initial.wordSealing decode writer value plaintext).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) :=
  (build_word_sealing_fits decode writer value plaintext before).mono
    (fun _ small => small.trans (build_slice_length plaintext))

/-- The allocator's actual returned Slice supplies the same structural cap on every prefixed/single refusal or success branch. -/
theorem build_word_prepare_fits (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) (before : State n source P KemSK) :
    ((Initial.wordPrepare decode allocation writer value plaintext).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  cases plaintext with
  | Single bytes => exact build_word_sealing_cap decode writer value bytes before
  | Prefixed header application =>
    unfold Initial.wordPrepare
    simp only [StateT.run_bind]
    apply allQueriesSatisfy_bind
    · exact no_seals_plaintext_fits _ _ (platform_class_bound .seal _ before)
    · intro actual
      cases actual.1 with
      | fail error => trivial
      | div => trivial
      | ok allocated =>
        cases allocated with
        | none => trivial
        | some bytes => exact build_word_sealing_cap decode writer value bytes actual.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_marker_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_marker_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_writer_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_writer_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_record_writer_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_record_writer_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_record_seal_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_record_seal_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_fits

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_slice_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_slice_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_cap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_seal_word_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_record_writer_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_record_seal_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_cap includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_slice_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_prepare_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_word_sealing_cap,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound]
