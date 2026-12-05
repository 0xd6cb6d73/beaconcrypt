-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationServerRecordExecutor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel
/-! The actual first-record seal carries its advanced kernel without reading it. These equations preserve every original AEAD, commitment, writer and rollback branch and change only the kernel of a successful response. They are source omission equations, with no secrecy, freshness or primitive assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust rust_bind)

def aead (pending : registration.ServerRecordAead) (kernel : Kernel) : registration.ServerRecordAead :=
  { pending with pending := { pending.pending with «seal» := { pending.pending.seal with advanced := kernel } } }

def commitment (pending : registration.ServerRecordCommitment) (kernel : Kernel) : registration.ServerRecordCommitment :=
  { pending with pending := { pending.pending with «seal» := { pending.pending.seal with advanced := kernel } } }

def write (pending : registration.ServerRecordWrite) (kernel : Kernel) : registration.ServerRecordWrite :=
  { pending with pending := { pending.pending with «seal» := { pending.pending.seal with advanced := kernel } } }

def result (kernel : Kernel) : RustM RegistrationServerRecordExecutor.Result → RustM RegistrationServerRecordExecutor.Result :=
  rust (fun response : registration.ServerResponseHash => { response with kernel := kernel })

theorem aead_request (pending : registration.ServerRecordAead) (kernel : Kernel) :
    (aead pending kernel).request = pending.request := rfl

theorem commitment_transcript (pending : registration.ServerRecordCommitment) (kernel : Kernel) :
    (commitment pending kernel).transcript = pending.transcript := rfl

theorem write_request (pending : registration.ServerRecordWrite) (kernel : Kernel) :
    (write pending kernel).request = pending.request := rfl

theorem aead_resume (pending : registration.ServerRecordAead) (kernel : Kernel)
    (reply : core.option.Option (Slice U8 × Std.Array U8 16#usize)) :
    (aead pending kernel).resume reply = rust (fun next => commitment next kernel) (pending.resume reply) := by
  cases reply with
  | none =>
    cases available : pending.pending.seal.logical.available <;>
      simp [registration.ServerRecordAead.resume, record_effects.SealAead.resume,
        record_effects.reject_send, ratchet.concrete.SendSeal.finish, ratchet.control.finish_send,
        aead, available, rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, pqxdh.server_abort_candidate]
  | some pair =>
    rcases pair with ⟨ciphertext, tag⟩
    let transcript := commitment.build_commitment_transcript pending.pending.seal.material.key.bytes
      pending.pending.seal.material.nonce.bytes pending.pending.seal.context.associated_data tag
      pending.pending.seal.sequence pending.pending.seal.context.sender_kid
    let finish : record_effects.SealAfterAead → RustM (core.result.Result registration.ServerRecordCommitment pqxdh.ServerState) := fun completed => do
      match completed with
      | .Rejected _ =>
        let rejected ← pqxdh.server_abort_candidate pending.state.candidate
        ok (.Err rejected)
      | .CommitmentRequested request => ok (.Ok ⟨pending.state, request⟩)
    change (do
      let completed ← (do
        let bytes ← transcript
        ok (record_effects.SealAfterAead.CommitmentRequested
          ⟨{ pending.pending.seal with advanced := kernel }, ciphertext, tag, bytes⟩))
      finish completed) = rust (fun next => commitment next kernel) (do
        let completed ← (do
          let bytes ← transcript
          ok (record_effects.SealAfterAead.CommitmentRequested
            ⟨pending.pending.seal, ciphertext, tag, bytes⟩))
        finish completed)
    simp only [bind_assoc, bind_tc_ok]
    rw [rust_bind]
    rfl

theorem commitment_resume (pending : registration.ServerRecordCommitment) (kernel : Kernel)
    (reply : core.option.Option (Std.Array U8 64#usize)) :
    (commitment pending kernel).resume reply = rust (fun next => write next kernel) (pending.resume reply) := by
  cases reply with
  | none =>
    cases available : pending.pending.seal.logical.available <;>
      simp [registration.ServerRecordCommitment.resume, record_effects.SealCommitment.resume,
        record_effects.reject_send, ratchet.concrete.SendSeal.finish, ratchet.control.finish_send,
        commitment, available, rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, pqxdh.server_abort_candidate]
  | some bytes => rfl

private def afterWrite (state : registration.ServerRecordState) (kernel : Kernel)
    (rejected : pqxdh.ServerState) (sr : record_effects.SealedRecord (Slice U8)) :
    RustM RegistrationServerRecordExecutor.Result := do
  let i ← core.slice.Slice.len state.application
  let o ← core.num.Usize.checked_add 8#usize i
  match o with
  | core.option.Option.None => ok (core.result.Result.Err rejected)
  | core.option.Option.Some length =>
    let i1 ← record.MESSAGE_OVERHEAD
    let o1 ← core.num.Usize.checked_add length i1
    match o1 with
    | core.option.Option.None => ok (core.result.Result.Err rejected)
    | core.option.Option.Some length1 =>
      let i2 ← core.slice.Slice.len sr.ciphertext
      if i2 != length1
      then ok (core.result.Result.Err rejected)
      else
        let a ←
          session.CompletedRegistrationBinding.impl.init_hash state.binding
        let a1 ←
          pqxdh.ServerRegistrationCandidate.impl.server_identity_public_key
            state.candidate
        let a2 ←
          pqxdh.ServerRegistrationCandidate.impl.ephemeral_public_key
            state.candidate
        let a3 ←
          pqxdh.ServerRegistrationCandidate.impl.kem_ciphertext
            state.candidate
        let r ←
          core.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i2
        match r with
        | core.result.Result.Ok length2 =>
          let «prefix» ←
            authentication.build_response_prefix a a1 a2 a3 length2
          let i3 ←
            pqxdh.ServerRegistrationCandidate.impl.key_id
              state.candidate
          let assigned_id ← authentication.encode_u64_le i3
          ok (core.result.Result.Ok
            {
              candidate := state.candidate,
              binding := state.binding,
              kernel,
              ciphertext := sr.ciphertext,
              «prefix»,
              assigned_id
            })
        | core.result.Result.Err _ => ok (core.result.Result.Err rejected)

private theorem afterWrite_map (state : registration.ServerRecordState) (old kernel : Kernel)
    (rejected : pqxdh.ServerState) (sr : record_effects.SealedRecord (Slice U8)) :
    afterWrite state kernel rejected sr = result kernel (afterWrite state old rejected sr) := by
  unfold afterWrite result
  repeat' first | rw [rust_bind] | congr 1; funext value | split
  all_goals rfl

theorem write_resume (pending : registration.ServerRecordWrite) (kernel : Kernel)
    (reply : core.option.Option (Slice U8)) :
    (write pending kernel).resume reply = result kernel (pending.resume reply) := by
  unfold registration.ServerRecordWrite.resume result
  rw [rust_bind]
  congr 1
  funext rejected
  cases reply with
  | none =>
    cases available : pending.pending.seal.logical.available <;>
      simp [record_effects.SealWrite.finish, ratchet.concrete.SendSeal.finish, ratchet.control.finish_send,
        write, available, rust,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful]
  | some ciphertext =>
    cases available : pending.pending.seal.logical.available <;>
      simp only [record_effects.SealWrite.finish, ratchet.concrete.SendSeal.impl.context,
        ratchet.concrete.SendSeal.impl.sequence, ratchet.concrete.SendSeal.finish,
        ratchet.control.finish_send, write, available, Bool.false_eq_true, ite_false, ite_true,
        bind_tc_ok]
    all_goals
      change afterWrite pending.state kernel rejected
        ⟨ciphertext, pending.pending.seal.context.target_kid, pending.pending.seal.sequence⟩ =
          result kernel (afterWrite pending.state pending.pending.seal.advanced rejected
            ⟨ciphertext, pending.pending.seal.context.target_kid, pending.pending.seal.sequence⟩)
      exact afterWrite_map _ _ _ _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_transcript
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead_resume
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.commitment_resume
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.write_resume
