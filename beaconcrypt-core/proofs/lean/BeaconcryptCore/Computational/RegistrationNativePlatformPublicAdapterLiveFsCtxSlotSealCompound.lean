-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealCharge
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRecordState

/-! The admitted compound source leaf is the same actual native AEAD and single charged World hash with the complete Word state. Marker and writer continuation composition retains the original chronological source effects; allocator and controller composition remains separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal
open BeaconcryptCore.Refinement CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The literal admitted compound leaf retains the exact native charge before its one actual shared hash in the whole Word state. -/
theorem source_core_word_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (key : CtxKey) (input : CtxSealInput) (before : StateH n source P KemSK) :
    (worldWorkH (sourceSealCore setup codec key input)).run before = (do
      let hashed ← (worldWorkH (effectsH (.inr (.hash (outerInput key input.nonce input.context
        (setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2))))).run (charged before)
      pure (⟨(setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).1,
        (setup.source.crypto.aeadSeal key.toList input.nonce.toList input.context.ad.bytes input.plaintext).2,
        setup.source.crypto.aeadSeal_tag_length _ _ _ _, hashed.1⟩, hashed.2)) := by
  rw [source_world_work_run, source_world_work_run]
  have native := native_sealing_run setup codec
    ⟨key.toList, input.nonce.toList, input.context.ad.bytes, input.plaintext⟩ before.1.1.server.world.world.primitive
  dsimp only [StateT.run] at native
  simp only [sourceSealCore, StateT.run]
  rw [native]
  simp only [simulateQ_pure, pure_bind, map_bind, map_pure]
  simp only [charged, replaceSourceRecord, bind_map_left]


variable [primitive : AdapterSealPrimitive.Operations]

/-- At the admitted plaintext boundary, the actual native reply, original seal/hash markers and mutable writer equal the same counted compound leaf and writer. -/
theorem source_plaintext_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (failure : primitive.Error) (erased : commitment.CommitmentTranscript)
    (write : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8)
    (fits : (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).1.length ≤ Usize.max)
    (before : StateH n source P KemSK) :
    ((do
      let result ← encrypt (sourceAead setup codec failure) pending.pending.seal.material.key.bytes
        pending.pending.seal.material.nonce.bytes plaintext pending.pending.seal.context.associated_data
      recordKindH .seal false
      RegistrationNativePlatformServerRecord.continueResult (do let reply ← result; pending.resume reply)
        (RegistrationNativePlatformCommitment.fromCommitment (recordHashH setup codec erased) write)) :
      HM (n := n) (source := source) (P := P) (KemSK := KemSK) _).run before =
    ((do
      let record ← worldWorkH (sourceSealCore setup codec
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
        ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending,
          RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending, TranscriptAuthParts.absSlice plaintext⟩)
      recordKindH .seal false
      recordKindH .hash false
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord write pending record) :
      HM (n := n) (source := source) (P := P) (KemSK := KemSK) _).run before := by
  rw [StateT.run_bind, source_encrypt_typed setup codec failure pending plaintext fits before]
  simp only [pure_bind, bind_tc_ok]
  rw [source_marked_hash_then_write]
  have tagBytes : PqxdhRefinement.absBytes
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.tagArray
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).2
        (setup.source.crypto.aeadSeal_tag_length _ _ _ _)) =
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).2 := by
    simp [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.tagArray,
      PqxdhRefinement.absBytes, List.map_map, Function.comp_def]
  rw [tagBytes]
  conv => rhs; rw [StateT.run_bind, source_core_word_run]
  simp only [bind_assoc, pure_bind]
  rw [StateT.run_bind]
  apply bind_congr
  intro raw
  have width : (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).2.length = 16 :=
    setup.source.crypto.aeadSeal_tag_length _ _ _ _
  change _ = ((do
    recordKindH .seal false
    recordKindH .hash false
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord write pending
      ⟨(RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).1,
       (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base setup.source pending plaintext).2, width, raw.1⟩) :
    HM (n := n) (source := source) (P := P) (KemSK := KemSK) _).run raw.2
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord,
    RegistrationRecordPrimitives.sealedBytes, dite_eq_left width,
    RegistrationAuthenticationShared.openedBytes, dite_eq_left fits]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_core_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_core_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_plaintext_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_plaintext_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_core_word_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.native_sealing_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_world_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_plaintext_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_encrypt_typed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marked_hash_then_write,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_core_word_run]
