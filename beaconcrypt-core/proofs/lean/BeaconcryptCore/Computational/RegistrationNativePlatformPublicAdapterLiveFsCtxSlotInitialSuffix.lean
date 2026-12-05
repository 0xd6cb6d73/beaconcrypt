-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialWriter

/-! The actual first-record seal and writer suffix retain the same typed record, complete reached Word, platform callback work and chronological markers. The local callback bits are eliminated by the literal source syntax, rather than by a caller coherence condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K : Type}

/-- The literal material seal enters the original writer only for its actual returned record; component refusal remains a separate result. -/
noncomputable def wordSealing (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) : ServiceM n source P KemSK (Result K) := do
  let reply ← recordSealWord decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext)
  match reply with
  | none => pure none
  | some record => do
      recordKind .seal false
      recordKind .hash false
      some <$> RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program (wordWriter writer) value record

private theorem suffix_bind_run {A B : Type}
    (work : QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (next : A → QueryM (n := n) (source := source) (P := P) (KemSK := KemSK) B)
    (seen : Bool) (before : State n source P KemSK) :
    (((work >>= next).run seen).run before) = (do
      let result ← (work.run seen).run before
      ((next result.1.1).run result.1.2).run result.2) := by
  simp only [StateT.run_bind]

private theorem sealing_dispatch_run (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (platform : P) (seen : Bool) (before : State n source P KemSK) :
    (((simulateQ (queries value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
      ((sealing decode (platformWriter writer) value plaintext).run (platform, false))).run seen).run before) = (do
      let sealed ← (((simulateQ (queries value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
        (Material.initialSeal decode value plaintext)).run seen).run before)
      match sealed.1.1 with
      | none => pure (((none, (platform, false)), sealed.1.2), sealed.2)
      | some record =>
          (fun result => (((some result.1, result.2), sealed.1.2), sealed.2)) <$>
            simulateQ ctxQueries (simulateQ Known.coin
              ((RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
                (platformWriter writer) value record).run (platform, false)))) := by
  change (((simulateQ (queries (n := n) (source := source) (P := P) (KemSK := KemSK) value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)) (do
    let reply ← Material.initialSeal decode value plaintext
    match reply with
    | none => pure (none, (platform, false))
    | some record => simulateQ Known.coin ((fun (result : RustM (core.result.Result
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) pqxdh.ServerState) × (P × Bool)) =>
        (some result.1, result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
          (platformWriter writer) value record).run (platform, false)))).run seen).run before) = _
  rw [simulateQ_bind, suffix_bind_run]
  apply bind_congr
  intro sealed
  cases sealed.1.1 with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some record =>
      rw [coin_word_run]
      simp only [simulateQ_map, Functor.map_map]

private theorem suffix_record_run (decode : RawDecoder)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (before : State n source P KemSK) :
    (recordSealWord decode value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
      (TranscriptAuthParts.absSlice plaintext)).run before = (do
      let reply ← simulateQ ctxQueries (Material.initialSeal decode value plaintext)
      pure (reply, match reply with
        | none => before
        | some record => replaceRecord (afterRecordSeal value.material
            (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
            record before.1.1.server.world.world) before)) := by
  rw [recordSealWord, world_work_run]
  simp only [recordSealWorld, StateT.run, map_bind, map_pure, Material.initialSeal]
  apply bind_congr
  intro reply
  cases reply <;> rfl

private theorem suffix_kind_run (kind : RegistrationWorldAgreement.RecordCall)
    (before : State n source P KemSK) :
    (recordKind kind false).run before = pure ((), recordKindState kind false before) := rfl

private theorem suffix_initial_run (decode : RawDecoder)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (seen : Bool) (before : State n source P KemSK) :
    (((simulateQ (queries value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
      (Material.initialSeal decode value plaintext)).run seen).run before) = (do
      let reply ← simulateQ ctxQueries (Material.initialSeal decode value plaintext)
      pure ((reply, true), match reply with
        | none => before
        | some record => recordKindState .hash false (recordKindState .seal false
            (replaceRecord (afterRecordSeal value.material
              (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
              record before.1.1.server.world.world) before)))) := by
  rw [initial_material_word, StateT.run_bind, suffix_record_run]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro reply
  cases reply <;> simp only [StateT.run_pure, StateT.run_bind, suffix_kind_run, pure_bind]

/-- The actual P-only seal client and its temporary bits equal the literal full-Word seal/writer suffix, with all marker decisions derived internally. -/
theorem sealing_word_run (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Slice U8) (platform : P) (before : State n source P KemSK) :
    (fun result => finishClient result.1 result.2) <$>
      (((simulateQ (queries value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
        ((sealing decode (platformWriter writer) value plaintext).run (platform, false))).run false).run before) =
      (wordSealing decode writer value plaintext).run (commitPlatform platform before) := by
  rw [sealing_dispatch_run, suffix_initial_run]
  unfold wordSealing
  rw [StateT.run_bind, suffix_record_run]
  simp only [map_bind, bind_assoc, pure_bind]
  apply bind_congr
  intro reply
  cases reply with
  | none =>
      simp only [map_pure, StateT.run_pure, finishClient, commitPlatform]
      rfl
  | some record =>
      simp only [StateT.run_bind, suffix_kind_run, pure_bind, StateT.run_map]
      rw [record_program_run]
      simp only [Functor.map_map, finishClient, finishWriter, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ite_false]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordSealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordSealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_word_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordSealing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordWriter,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_word_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.wordSealing excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
