-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal
import BeaconcryptCore.Refinement.RegistrationPublication
/-! The actual raw first-record writer copies its three source chunks after the real successful reservation. The source continuation checks the complete ciphertext length and builds the actual response prefix; this is source liveness rather than a supplied successful-record premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame)
abbrev Base := StateT Unit ProbComp

def encoded (body : Slice U8) (nine : body.val.length = 9)
    (tag : Std.Array U8 16#usize) (digest : Std.Array U8 64#usize) : Slice U8 :=
  ⟨body.val ++ tag.val ++ digest.val, by
    simp only [List.length_append, nine, tag.property, digest.property]
    scalar_tac⟩

/-- The literal dynamic raw helper returns all three source chunks in order. -/
theorem raw (body : Slice U8) (nine : body.val.length = 9)
    (tag : Std.Array U8 16#usize) (digest : Std.Array U8 64#usize) :
    RegistrationNativePlatformSourceCompletion.writeWith (RegistrationNativePlatformConcreteSource.helper reserveFrame)
      (.Raw (Std.Array.make 3#usize [body, tag.to_slice, digest.to_slice])) =
    pure (.ok (.Some (encoded body nine tag digest))) := by
  change AdapterRecordNativeWriter.borrow <$>
    AdapterRecordRawBytes.raw (RegistrationNativePlatformConcreteSource.rawAllocation reserveFrame)
      RegistrationNativePlatformConcreteSource.serializer body tag.to_slice digest.to_slice = _
  rw [AdapterRecordRawBytes.raw_run _ _ _ _ _ 25#usize 89#usize
    (by simp only [Std.Array.to_slice, nine, tag.property]; rfl)
    (by simp only [Std.Array.to_slice, digest.property]; rfl)]
  simp only [RegistrationNativePlatformConcreteSource.rawAllocation, reserveFrame, map_pure, pure_bind]
  rw [AdapterRecordNativeWriter.borrow_exact]
  rfl

/-- The complete encoded first-record body has exactly the size checked by the real source continuation. -/
theorem encoded_length (body : Slice U8) (nine : body.val.length = 9)
    (tag : Std.Array U8 16#usize) (digest : Std.Array U8 64#usize) :
    (encoded body nine tag digest).val.length = 89 := by
  simp only [encoded, List.length_append, nine, tag.property, digest.property]
  rfl

/-- The source writer's actual successful reply passes its original length gates and retains the owned advanced kernel. -/
theorem resume (pending : registration.ServerRecordWrite) (one : pending.state.application.val.length = 1)
    (ciphertext : Slice U8) (size : ciphertext.val.length = 89) :
    ∃ completed, pending.resume (.Some ciphertext) = .ok (.Ok completed) ∧
      completed.candidate = pending.state.candidate ∧ completed.binding = pending.state.binding ∧
      completed.kernel = pending.pending.seal.advanced ∧ completed.ciphertext = ciphertext := by
  have applicationLen : pending.state.application.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    exact one
  have ciphertextLen : ciphertext.len = 89#usize := by
    apply UScalar.eq_of_val_eq
    exact size
  have overhead : record.MESSAGE_OVERHEAD = .ok 80#usize := by
    simpa only [record.MESSAGE_OVERHEAD, record.COMMITMENT_SIZE, commitment.AEAD_TAG_SIZE] using
      PqxdhRefinement.usize_add_eq 64#usize 16#usize 80#usize (by simp)
  obtain ⟨responsePrefix, prefixRun⟩ := BeaconcryptCore.PanicFreedom.Authentication.build_response_prefix_total
    pending.state.binding.init_hash pending.state.candidate.server_identity_public_key
    pending.state.candidate.ephemeral_public_key pending.state.candidate.kem_ciphertext 89#u64
  obtain ⟨identifier, identifierRun⟩ := BeaconcryptCore.PanicFreedom.Authentication.encode_u64_le_total pending.state.candidate.key_id
  have addApplication := FrameCodecWriteBytes.checked_add_some 8#usize 1#usize 9#usize (by decide)
  have addOverhead := FrameCodecWriteBytes.checked_add_some 9#usize 80#usize 89#usize (by decide)
  have convertLength : core.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 89#usize = .ok (.Ok 89#u64) := by
    have upper : 89 ≤ (UScalar.cast .Usize core.num.U64.MAX).val := by
      rw [UScalar.cast_val_eq]
      cases System.Platform.numBits_eq <;> norm_num [UScalarTy.numBits, core.num.U64.MAX, U64.rMax, *]
    have lower : (UScalar.cast .Usize core.num.U64.MIN).val = 0 := by
      simp [UScalar.cast_val_eq, core.num.U64.MIN]
    have cast : UScalar.cast .U64 89#usize = 89#u64 := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
      rfl
    unfold core.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    simp only [lift, bind_tc_ok]
    split_ifs with high low
    · exfalso
      scalar_tac
    · exfalso
      scalar_tac
    · rw [cast]
  simp only [registration.ServerRecordWrite.resume, pqxdh.server_abort_candidate,
    RecordEffects.seal_write_finish_exact, bind_tc_ok, core.slice.Slice.len, rust_primitives.slice.slice_length,
    applicationLen, addApplication, overhead, addOverhead,
    session.CompletedRegistrationBinding.impl.init_hash,
    pqxdh.ServerRegistrationCandidate.impl.server_identity_public_key,
    pqxdh.ServerRegistrationCandidate.impl.ephemeral_public_key,
    pqxdh.ServerRegistrationCandidate.impl.kem_ciphertext]
  dsimp! only
  simp only [ciphertextLen, convertLength, bind_tc_ok]
  simp only [pqxdh.ServerRegistrationCandidate.impl.key_id, bind_tc_ok]
  rw [prefixRun, identifierRun]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.encoded_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.encoded_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.resume
