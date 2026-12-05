-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter
/-! Actual first-record source suffix liveness for the one-byte control application. RustM gates, mutable hash replacement, dynamic raw writing and complete World/platform state remain in the literal source computation. These are local source cuts, not an initialized freshness conclusion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter (encoded encoded_length)
variable {n : Nat} {Reader Response : Type}
abbrev Local := RegistrationServerRootCompiler.Local n
abbrev Base := StateT Unit ProbComp
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "write" => RegistrationNativePlatformSourceBuild.write helper

/-- The actual source write wrapper retains its reached chronological record-kind journal. -/
theorem write_raw (body : Slice U8) (nine : body.val.length = 9)
    (tag : Std.Array U8 16#usize) (digest : Std.Array U8 64#usize) (before : Local (n := n)) :
    (write (.Raw (Std.Array.make 3#usize [body, tag.to_slice, digest.to_slice]))).run before =
      pure (.ok (.Some (encoded body nine tag digest)),
        {before with recordRequests := before.recordRequests ++ [.write]}) := by
  rw [RegistrationNativePlatformSourceBuild.write_run,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.raw body nine tag digest]
  rfl

/-- Complete actual raw writing and the source's original length gates preserve the same owned advanced kernel. -/
theorem from_write (pending : registration.ServerRecordWrite)
    (one : pending.state.application.val.length = 1)
    (nine : pending.pending.ciphertext.val.length = 9)
    (raw : pending.pending.seal.context.encoding = .Raw) (before : Local (n := n)) :
    ∃ completed after, (RegistrationNativePlatformServerRecord.fromWrite write pending).run before =
      pure (.ok (.Ok completed), after) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val.length = 89 := by
  have request : pending.request = .ok (.Raw (Std.Array.make 3#usize
      [pending.pending.ciphertext, pending.pending.tag.to_slice, pending.pending.commitment.to_slice])) := by
    simp only [registration.ServerRecordWrite.request, record_effects.SealWrite.request,
      core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
      ratchet.concrete.SendSeal.impl.context, bind_tc_ok, raw]
  obtain ⟨completed, resumed, candidate, binding, kernel, ciphertext⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceWriter.resume pending one
      (encoded pending.pending.ciphertext nine pending.pending.tag pending.pending.commitment)
      (encoded_length _ _ _ _)
  refine ⟨completed, {before with recordRequests := before.recordRequests ++ [.write]}, ?_, candidate, binding, kernel, ?_⟩
  · simp only [RegistrationNativePlatformServerRecord.fromWrite, request,
      RegistrationNativePlatformServerRecord.continueWith, StateT.run_bind,
      write_raw _ nine, pure_bind, StateT.run_pure, bind_tc_ok, resumed]
  · rw [ciphertext]
    exact encoded_length _ _ _ _

/-- Actual mutable source hashing followed by real raw writing completes on every supported source reply. -/
theorem from_commitment (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (pending : registration.ServerRecordCommitment) (one : pending.state.application.val.length = 1)
    (nine : pending.pending.ciphertext.val.length = 9)
    (raw : pending.pending.seal.context.encoding = .Raw) (before : Local (n := n)) (previous : Unit)
    (result : (RustM RegistrationServerRecordExecutor.Result × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCommitment.fromCommitment
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) write pending).run before).run previous)) :
    ∃ completed, result.1.1 = .ok (.Ok completed) ∧ completed.candidate = pending.state.candidate ∧
      completed.binding = pending.state.binding ∧ completed.kernel = pending.pending.seal.advanced ∧
      completed.ciphertext.val.length = 89 := by
  rw [RegistrationNativePlatformCommitment.fromCommitment_run] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨hashed, called, continued⟩ := supported
  obtain ⟨digest, returned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourcePrimitives.source_hash
    hmac codec erased pending.pending.transcript before previous hashed called
  rw [returned] at continued
  obtain ⟨next, resumed, state, sealSame, body, tag, commitment⟩ :=
    RegistrationRecords.server_commitment_reply_refines pending (RegistrationAuthenticationShared.digestArray digest)
  simp only [bind_tc_ok, resumed, RegistrationNativePlatformServerRecord.continueResult] at continued
  obtain ⟨completed, after, ended, candidate, binding, kernel, length⟩ := from_write next
    (by simpa only [state] using one) (by simpa only [body] using nine) (by simpa only [sealSame] using raw) hashed.1.2
  rw [ended] at continued
  simp only [StateT.run_pure, mem_support_pure_iff] at continued
  refine ⟨completed, ?_, ?_, ?_, ?_, length⟩
  · exact congrArg (fun value => value.1.1) continued
  · simpa only [state] using candidate
  · simpa only [state] using binding
  · simpa only [sealSame] using kernel

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.write_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.write_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.from_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.from_write

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.from_commitment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix.from_commitment
