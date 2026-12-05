-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotWorldFrame

/-! The original Server commitment callback is exactly one actual shared World hash followed by its original hash marker, with the same mutable-transcript erasure and complete reached state. This source-only interface does not issue a second hash after a combined CTX seal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The source commitment oracle uses the literal charged shared hash and original persistent hash marker. -/
noncomputable def sourceHash : QueryImpl CtxRomAuth.CtxRO
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK)) := fun query => do
  let digest ← worldWorkH (effectsH (.inr (.hash query.2)))
  recordKindH .hash false
  pure digest

/-- The literal complete Word callback is the same single-hash mutable-transcript callback, without a supplied source or frame equation. -/
theorem source_hash_callback
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased transcript : commitment.CommitmentTranscript) :
    recordHashH (n := n) (source := source) (P := P) setup codec erased transcript =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback sourceHash erased transcript := by
  simp only [recordHashH, recordCallbacksH, RegistrationRecordPrimitives.callbacks,
    RegistrationAuthenticationShared.callbacks, MldsaSharedNative.authLift,
    simulateQ_map, simulateQ_spec_query, sharedH,
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback, sourceHash,
    bind_pure_comp, bind_map_left, map_bind]
  rfl


private def marked (kind : RegistrationWorldAgreement.RecordCall) (before : StateH n source P KemSK) :
    StateH n source P KemSK :=
  (({before.1.1 with server := {before.1.1.server with world := {before.1.1.server.world with
    recordRequests := before.1.1.server.world.recordRequests ++ [kind]}}}, before.1.2), before.2)

private theorem source_marker_run (kind : RegistrationWorldAgreement.RecordCall) (before : StateH n source P KemSK) :
    (recordKindH kind false).run before = pure ((), marked kind before) := by
  simp only [recordKindH, nativeWorkH, StateT.run, map_pure]
  rfl

/-- A source-only uncharged marker commutes with an actual World-coordinate callback, retaining its complete result and every other coordinate. -/
theorem source_marker_world {A : Type} (kind : RegistrationWorldAgreement.RecordCall)
    (work : StateT (WorldH n) (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec)) A) :
    (recordKindH (source := source) (P := P) (KemSK := KemSK) kind false >>= fun _ => worldWorkH work) = (do
      let result ← worldWorkH work
      recordKindH kind false
      pure result) := by
  funext before
  change ((recordKindH kind false >>= fun _ => worldWorkH work) : HM (source := source) (P := P) (KemSK := KemSK) A).run before =
    ((do let result ← worldWorkH work; recordKindH kind false; pure result) : HM (source := source) (P := P) (KemSK := KemSK) A).run before
  simp only [StateT.run_bind, StateT.run_map, source_marker_run, source_world_work_run,
    pure_bind, bind_pure_comp, map_pure, Functor.map_map]
  simp only [marked, replaceSourceRecord]


/-- Actual successful AEAD resumption fuses its one mutable commitment hash with the original fallible writer in the full Word monad. -/
theorem source_hash_then_write
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased : commitment.CommitmentTranscript)
    (write : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (ciphertext : Slice U8) (tag : Std.Array U8 16#usize) :
    RegistrationNativePlatformServerRecord.continueResult (pending.resume (.Some (ciphertext, tag)))
      (RegistrationNativePlatformCommitment.fromCommitment (recordHashH setup codec erased) write) = (do
        let digest ← sourceHash ((), CtxRomAuth.outerInput
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending)
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending) (PqxdhRefinement.absBytes tag))
        RegistrationNativePlatformServerRecord.fromWrite write
          ⟨pending.state, ⟨pending.pending.seal, ciphertext, tag, RegistrationAuthenticationShared.digestArray digest⟩⟩) := by
  have same : recordHashH (n := n) (source := source) (P := P) setup codec erased =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback sourceHash erased :=
    funext (source_hash_callback setup codec erased)
  rw [same]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hash_then_write
    sourceHash erased write pending ciphertext tag


/-- Fusing the existing seal/hash pair retains the original seal-then-hash marker order and the complete reached writer state. -/
theorem source_marked_hash_then_write
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased : commitment.CommitmentTranscript)
    (write : record_effects.RecordWriteRequest → HM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (ciphertext : Slice U8) (tag : Std.Array U8 16#usize) :
    (do
      recordKindH .seal false
      RegistrationNativePlatformServerRecord.continueResult (pending.resume (.Some (ciphertext, tag)))
        (RegistrationNativePlatformCommitment.fromCommitment (recordHashH setup codec erased) write)) = (do
      let digest ← worldWorkH (effectsH (.inr (.hash (CtxRomAuth.outerInput
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending)
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending) (PqxdhRefinement.absBytes tag)))))
      recordKindH .seal false
      recordKindH .hash false
      RegistrationNativePlatformServerRecord.fromWrite write
        ⟨pending.state, ⟨pending.pending.seal, ciphertext, tag, RegistrationAuthenticationShared.digestArray digest⟩⟩) := by
  rw [source_hash_then_write]
  simp only [sourceHash, bind_assoc, pure_bind]
  conv => lhs; rw [← bind_assoc]
  rw [source_marker_world]
  simp only [bind_assoc, pure_bind]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourceHash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourceHash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_callback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_callback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marker_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marker_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_then_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_then_write

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marked_hash_then_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marked_hash_then_write

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.sourceHash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.effectsH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marked_hash_then_write includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_marker_world,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_then_write]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_then_write includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.source_hash_callback,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hash_then_write]
