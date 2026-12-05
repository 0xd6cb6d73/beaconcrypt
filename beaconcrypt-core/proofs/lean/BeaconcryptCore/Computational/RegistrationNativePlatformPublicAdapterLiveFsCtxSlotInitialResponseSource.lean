-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialPrepareSource

/-! Actual initial responses retain their complete opaque advanced kernel. Pure result maps restore that kernel from the literal source continuation, without inferring it from rendered bytes or requiring an injective rendering. All Rust/refusal and complete state coordinates remain unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
variable {K L : Type}

/-- Map only the complete opaque response kernel and retain every original public response field. -/
def projectResponse (project : K → L)
    (value : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K) :
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response L :=
  ⟨value.candidate, value.binding, project value.kernel, value.ciphertext, value.prefix, value.assigned_id⟩

/-- Outer component refusal and every Rust/control result are retained while projecting a successful opaque kernel. -/
def projectResult (project : K → L) (result : Result K) : Result L :=
  result.map (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectResponse project))

/-- This source-only result map restores the supplied complete kernel after the unread native placeholder; it makes no claim for arbitrary unrelated replies. -/
def restoreResult (project : K → L) (kernel : K) (result : Result K) : Result L :=
  result.map (fun reply => RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
    (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project kernel))
    (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse
        (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)) reply))

private theorem rust_restore (project : K → L) (kernel : K) (outcome : RustM RegistrationServerRecordExecutor.Result) :
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust (projectResponse project)
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response kernel) outcome) =
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project kernel))
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse
          (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel))
        (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
          (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response kernel) outcome)) := by
  cases outcome with
  | fail | div => rfl
  | ok reply => cases reply <;> rfl

/-- The actual consumed-record writer produces its supplied opaque kernel by literal construction, so the two complete result views agree without a caller kernel equality. -/
theorem record_result_restore {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : K → L)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (record : CtxRomAuth.CtxRomRecord) :
    (fun result => projectResult project (some result)) <$>
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record =
    (fun result => restoreResult project value.kernel (some result)) <$>
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program
  simp only [Functor.map_map, projectResult, restoreResult, Option.map_some]
  apply congrArg (fun f => f <$> _)
  funext outcome
  exact congrArg some (rust_restore project value.kernel outcome)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Every actual seal/writer outcome keeps its input opaque kernel; both complete response views agree before any source interpretation. -/
theorem word_sealing_result_restore (project : K → L) (decode : AdaptiveCtxReceive.RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) (plaintext : Slice U8) :
    projectResult project <$> wordSealing (n := n) (source := source) (P := P) (KemSK := KemSK) decode writer value plaintext =
      restoreResult project value.kernel <$> wordSealing decode writer value plaintext := by
  unfold wordSealing
  rw [map_bind, map_bind]
  apply bind_congr
  intro reply
  cases reply with
  | none => simp only [map_pure]; rfl
  | some record =>
      simp only [map_bind]
      apply bind_congr
      intro _seal
      apply bind_congr
      intro _hash
      simpa only [Functor.map_map] using record_result_restore project (wordWriter writer) value record

/-- Fallible initial preparation preserves this complete result view through overflow, reservation errors and component refusal without a caller kernel condition. -/
theorem word_prepare_result_restore (project : K → L) (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) :
    projectResult project <$> wordPrepare (n := n) (source := source) (P := P) (KemSK := KemSK) decode allocation writer value plaintext =
      restoreResult project value.kernel <$> wordPrepare decode allocation writer value plaintext := by
  cases plaintext with
  | Single bytes => exact word_sealing_result_restore project decode writer value bytes
  | Prefixed header application =>
      unfold wordPrepare
      rw [map_bind, map_bind]
      apply bind_congr
      intro allocated
      cases allocated with
      | fail error =>
          simp only [map_bind]
          apply bind_congr
          intro _seal
          simp only [map_pure]; rfl
      | div =>
          simp only [map_bind]
          apply bind_congr
          intro _seal
          simp only [map_pure]; rfl
      | ok reply =>
          cases reply with
          | none =>
              simp only [map_bind]
              apply bind_congr
              intro _seal
              simp only [map_pure]; rfl
          | some bytes => exact word_sealing_result_restore project decode writer value bytes

/-- The literal complete client establishes opaque-kernel restoration internally for every allocator/writer/Rust outcome and every full Word state. -/
theorem word_client_result_restore (project : K → L) (decode : AdaptiveCtxReceive.RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K) :
    projectResult project <$> wordClient (n := n) (source := source) (P := P) (KemSK := KemSK) decode allocation writer value =
      restoreResult project value.kernel <$> wordClient decode allocation writer value := by
  have same : wordClient (n := n) (source := source) (P := P) (KemSK := KemSK) decode allocation writer value =
      wordPrepare decode allocation writer value
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context) := by
    funext before
    exact client_word_run decode allocation writer value before
  rw [same]
  exact word_prepare_result_restore project decode allocation writer value _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResponse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResponse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.restoreResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.restoreResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_result_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_result_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_sealing_result_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_sealing_result_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_prepare_result_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_prepare_result_restore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_result_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_result_restore

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResult includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.projectResponse,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_result_restore includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_prepare_result_restore]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_prepare_result_restore includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_sealing_result_restore,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.record_result_restore]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.restoreResult excludes [
  _root_.Pqxdh.Crypto.aeadSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
