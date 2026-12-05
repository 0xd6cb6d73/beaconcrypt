-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealCompound

/-! The complete current source first-record callback preserves fallible prefix allocation and its unconditional entered-seal marker. Existing conversion and AEAD length contracts derive the admitted compound leaf internally; one counted hash, the original marker order and every reached writer state remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal
open BeaconcryptCore.Refinement CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {I KemSK P E Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]

/-- Literal allocation failures retain their full reached state and the seal marker of the already entered original callback. -/
noncomputable def sourcePrepare
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E
      (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM RegistrationServerRecordExecutor.Result)) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM RegistrationServerRecordExecutor.Result) :=
  match plaintext with
  | .Single bytes => next bytes
  | .Prefixed header application => do
      let result ← (AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
      match result with
      | .fail error => do recordKindH .seal false; pure (.fail error)
      | .div => do recordKindH .seal false; pure .div
      | .ok none => do recordKindH .seal false; pure (.ok (.Err previous))
      | .ok (some bytes) => next bytes

/-- The actual full-state source allocation, native seal, one commitment hash, chronological markers and writer derive the compound normal form using only the original conversion and length contracts. -/
theorem source_from_aead
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (write : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash
      (sealingH setup codec view failure allocation) (recordHashH setup codec erased) write pending =
    sourcePrepare (fun before capacity => platformWorkH (allocation before capacity))
      pending.state.candidate.previous_state
      (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext pending.pending.seal.context)
      (fun plaintext => do
        let record ← worldWorkH (sourceSealCore setup codec
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
          ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending,
            RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending, TranscriptAuthParts.absSlice plaintext⟩)
        recordKindH .seal false
        recordKindH .hash false
        RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord write pending record) := by
  have fits : (plaintext : Slice U8) →
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).1.length ≤ Usize.max :=
    fun plaintext => (length _ _ _ _).trans
      (by simpa only [TranscriptAuthParts.absSlice, List.length_map] using plaintext.property)
  have plaintext_source (plaintext : Slice U8) :
      (do
        let result ← encrypt (sourceAead setup codec failure) pending.pending.seal.material.key.bytes
          pending.pending.seal.material.nonce.bytes plaintext pending.pending.seal.context.associated_data
        recordKindH .seal false
        RegistrationNativePlatformServerRecord.continueResult (do let reply ← result; pending.resume reply)
          (RegistrationNativePlatformCommitment.fromCommitment (recordHashH setup codec erased) write)) =
      (do
        let record ← worldWorkH (sourceSealCore setup codec
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
          ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending,
            RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending, TranscriptAuthParts.absSlice plaintext⟩)
        recordKindH .seal false
        recordKindH .hash false
        RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord write pending record) := by
    funext before
    exact source_plaintext_run setup codec failure erased write pending plaintext (fits plaintext) before
  unfold RegistrationNativePlatformSourceRecord.fromAeadWithHash
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSource.aead_request]
  simp only [RegistrationNativePlatformServerRecord.continueWith]
  rw [source_sealing setup codec view converted]
  cases prefixRun : pending.pending.seal.context.prefix with
  | none =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, prefixRun,
        RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal, sourcePrepare, bind_assoc]
      exact plaintext_source _
  | some header =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, prefixRun,
        RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal, sourcePrepare, bind_assoc]
      apply bind_congr
      intro joined
      cases joined with
      | fail error =>
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,
            pure_bind, bind_tc_fail, RegistrationNativePlatformServerRecord.continueResult]
      | div =>
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,
            pure_bind, bind_tc_div, RegistrationNativePlatformServerRecord.continueResult]
      | ok optional =>
          cases optional with
          | none =>
              simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,
                pure_bind, bind_tc_ok]
              rw [RegistrationNativePlatformPublicAdapterInitialPayloadSource.seal_refused]
              rfl
          | some plaintext => exact plaintext_source plaintext

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourcePrepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourcePrepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_from_aead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_from_aead

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourcePrepare includes [
  BeaconcryptCore.Refinement.AdapterSealJoinBytes.join,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_from_aead includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_sealing,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_plaintext_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.aead_request,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSource.seal_refused]
