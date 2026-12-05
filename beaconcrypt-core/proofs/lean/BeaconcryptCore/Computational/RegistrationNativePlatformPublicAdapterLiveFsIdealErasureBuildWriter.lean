-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBundleCompiled
/-! The original first-record writer commits its actual returned platform state and entered-callback marker. The complete writer action factors through the named whole-plaintext field view, retaining original Rust outcomes and the same reached Word state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual uncharged marker appends the original tag and changes no physical owner field. -/
def recordViewedMarker (kind : RegistrationWorldAgreement.RecordCall)
    (before : SlotViewType n source P KemSK) : SlotViewType n source P KemSK :=
  let server := before.1.1.1
  let marked := { server with world := { server.world with
    recordRequests := fun key cache => server.world.recordRequests key cache ++ [kind] } }
  ((replaceViewedServer (source := source) marked before.1.1, before.1.2.1, before.1.2.2), before.2)

/-- Each current/saved projection retains the same literal marker update. -/
theorem record_marker_view (direction : Direction) (position : Nat)
    (kind : RegistrationWorldAgreement.RecordCall) (before : State n source P KemSK) :
    slotView direction position (recordKindState kind false before) =
      recordViewedMarker (source := source) kind (slotView direction position before) := rfl

/-- Commit the actual returned platform and emit a write marker exactly when the original writer was entered. -/
def finishViewedWriter {A : Type} (result : A × (P × Bool))
    (before : SlotViewType n source P KemSK) : A × SlotViewType n source P KemSK :=
  let committed := replaceViewedPlatform (source := source) result.2.1 before
  (result.1, if result.2.2 then recordViewedMarker (source := source) .write committed else committed)

/-- The actual writer commit preserves the whole reached view without a platform frame. -/
theorem finish_writer_view {A : Type} (direction : Direction) (position : Nat)
    (result : A × (P × Bool)) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) (Initial.finishWriter result before) =
      finishViewedWriter (source := source) result (slotView direction position before) := by
  rcases result with ⟨reply, platform, entered⟩
  cases entered <;> rfl

/-- Run the unchanged original writer computation from the retained platform coordinate. -/
noncomputable def erasedFirstWriter
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec)
      (RustM RegistrationServerRecordExecutor.Result) :=
  fun before => (fun result => finishViewedWriter (source := source) result before) <$>
    simulateQ ctxQueries (simulateQ Known.coin
      ((RegistrationNativePlatformServerRecord.fromWrite (Initial.platformWriter writer) pending).run
        (viewedPlatform before, false)))

/-- The full original writer reply and full reached Word/P commit are one exact joint computation. -/
theorem first_writer_view (direction : Direction) (position : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordWrite) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) pending).run before =
      (erasedFirstWriter (source := source) writer pending).run (slotView direction position before) := by
  rw [Initial.from_write_run]
  simp only [erasedFirstWriter, StateT.run, Functor.map_map, viewedPlatform_slotView]
  apply congrArg (fun f => f <$> simulateQ ctxQueries (simulateQ Known.coin
    ((RegistrationNativePlatformServerRecord.fromWrite (Initial.platformWriter writer) pending).run
      (before.1.1.platform, false))))
  funext result
  exact finish_writer_view direction position result before

/-- Fits determines the complete original writer work, including all platform effects. -/
theorem erased_first_writer_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right) :
    erasedFirstWriter (n := n) (source := source) (KemSK := KemSK) writer left =
      erasedFirstWriter (source := source) writer right := by
  have work := from_write_fits_congr keep fits (Initial.platformWriter writer) left right same
  exact congrArg (fun action : StateT (P × Bool) ProbComp (RustM RegistrationServerRecordExecutor.Result) =>
    fun before : SlotViewType n source P KemSK =>
      (fun result => finishViewedWriter (source := source) result before) <$>
        simulateQ ctxQueries (simulateQ Known.coin (action.run (viewedPlatform before, false)))) work

/-- Equal approved W1 field views and entering Word views give the same entire actual writer law. -/
theorem first_writer_joint_congr {K : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (left right : registration.ServerRecordWrite)
    (same : recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) left =
      recordWriteView (fun bytes => keep (TranscriptAuthParts.absSlice bytes)) right)
    (before after : State n source P KemSK)
    (entering : slotView direction position before = slotView direction position after) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) left).run before =
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformServerRecord.fromWrite (Initial.wordWriter writer) right).run after := by
  rw [first_writer_view, first_writer_view, entering,
    erased_first_writer_congr keep direction position fits writer left right same]

/-- Representation refusal and successful record conversion share the original complete platform computation. -/
noncomputable def erasedFirstRecordWriter
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (record : CtxRomAuth.CtxRomRecord) :=
  fun before : SlotViewType n source P KemSK =>
    (fun result => finishViewedWriter (source := source) result before) <$>
      simulateQ ctxQueries (simulateQ Known.coin
        ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (Initial.platformWriter writer)
          pending record).run (viewedPlatform before, false)))

/-- The actual record conversion retains every original Rust/refusal branch and complete reached state. -/
theorem first_record_writer_view (direction : Direction) (position : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (record : CtxRomAuth.CtxRomRecord) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (Initial.wordWriter writer) pending record).run before =
      erasedFirstRecordWriter (source := source) writer pending record (slotView direction position before) := by
  rw [Initial.from_record_run]
  simp only [erasedFirstRecordWriter, Functor.map_map, viewedPlatform_slotView]
  apply congrArg (fun f => f <$> simulateQ ctxQueries (simulateQ Known.coin
    ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord (Initial.platformWriter writer)
      pending record).run (before.1.1.platform, false))))
  funext result
  exact finish_writer_view direction position result before

/-- The same opaque advanced kernel is restored over the unchanged original writer computation. -/
noncomputable def erasedFirstRecordProgram {Kernel : Type}
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (record : CtxRomAuth.CtxRomRecord) := fun before : SlotViewType n source P KemSK =>
  (fun result => finishViewedWriter (source := source) result before) <$>
    simulateQ ctxQueries (simulateQ Known.coin
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.platformWriter writer)
        value record).run (viewedPlatform before, false)))

/-- The actual complete first-record writer program preserves its reply and entire original reached Word/P jointly. -/
theorem first_record_program_view {Kernel : Type} (direction : Direction) (position : Nat)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending Kernel)
    (record : CtxRomAuth.CtxRomRecord) (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.wordWriter writer) value record).run before =
      erasedFirstRecordProgram (source := source) writer value record (slotView direction position before) := by
  rw [Initial.record_program_run]
  simp only [erasedFirstRecordProgram, Functor.map_map, viewedPlatform_slotView]
  apply congrArg (fun f => f <$> simulateQ ctxQueries (simulateQ Known.coin
    ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (Initial.platformWriter writer)
      value record).run (before.1.1.platform, false))))
  funext result
  exact finish_writer_view direction position result before

#guard_full_output_values first_writer_joint_congr includes [first_writer_view, erased_first_writer_congr]
#guard_full_output_values erased_first_writer_congr includes [from_write_fits_congr]
#guard_full_output_values first_record_program_view includes [Initial.record_program_run, finish_writer_view]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedMarker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.recordViewedMarker

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_marker_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_marker_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finishViewedWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_writer_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_writer_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_first_writer_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erased_first_writer_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_joint_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_writer_joint_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstRecordWriter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstRecordWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_writer_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_writer_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstRecordProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstRecordProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_record_program_view
