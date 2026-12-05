-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBranches
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceRecord
/-! Structural composition for the original first-record suffix retains every Rust failure/refusal and actual reached callback state. Its local leaf certificates are discharged by the concrete sealing, shared-hash and writer proofs before any stop endpoint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (CellSpec)
variable {State : Type}
variable (write : record_effects.RecordWriteRequest → StateT State (OracleComp CellSpec) (RustM (core.option.Option (Slice U8))))
variable (quietWrite : ∀ request state, ((write request).run state).AllQueriesSatisfy NonReveal)
include quietWrite

/-- The actual source write continuation retains the callback's reached state in every outcome. -/
theorem write_suffix_quiet (pending : registration.ServerRecordWrite) (state : State) :
    ((RegistrationNativePlatformServerRecord.fromWrite write pending).run state).AllQueriesSatisfy NonReveal := by
  apply rust_branch_quiet
  intro request
  apply state_bind_quiet
  · exact quietWrite request
  · intro _ _
    exact allQueriesSatisfy_pure _ _

variable (hash : commitment.CommitmentTranscript → StateT State (OracleComp CellSpec) RegistrationNativePlatformCommitment.HashReply)
variable (quietHash : ∀ transcript state, ((hash transcript).run state).AllQueriesSatisfy NonReveal)
include quietHash

/-- The exact mutable-transcript hash branch passes its actual response to the writer continuation. -/
theorem commitment_suffix_quiet (pending : registration.ServerRecordCommitment) (state : State) :
    ((RegistrationNativePlatformCommitment.fromCommitment hash write pending).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformCommitment.fromCommitment RegistrationNativePlatformServerRecord.continueWith
  cases opening : pending.transcript_mut with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok selected =>
    apply state_bind_quiet
    · exact quietHash selected.1
    · intro result before
      unfold RegistrationNativePlatformServerRecord.continueResult
      cases resumed : (do let reply ← result; (selected.2 reply.2).resume reply.1) with
      | fail error => exact allQueriesSatisfy_pure _ _
      | div => exact allQueriesSatisfy_pure _ _
      | ok outcome => cases outcome with
        | Err previous => exact allQueriesSatisfy_pure _ _
        | Ok next => exact write_suffix_quiet write quietWrite next before

variable (sealing : record_effects.AeadSealRequest → StateT State (OracleComp CellSpec) (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
variable (quietSeal : ∀ request state, ((sealing request).run state).AllQueriesSatisfy NonReveal)
include quietSeal

/-- The actual AEAD/hash/write source suffix is quiet once its individual leaves are certified. -/
theorem record_suffix_quiet (pending : registration.ServerRecordAead) (state : State) :
    ((RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash write pending).run state).AllQueriesSatisfy NonReveal := by
  apply rust_branch_quiet
  intro request
  apply state_bind_quiet
  · exact quietSeal request
  · intro result before
    unfold RegistrationNativePlatformServerRecord.continueResult
    cases resumed : (do let reply ← result; pending.resume reply) with
    | fail error => exact allQueriesSatisfy_pure _ _
    | div => exact allQueriesSatisfy_pure _ _
    | ok outcome => cases outcome with
      | Err previous => exact allQueriesSatisfy_pure _ _
      | Ok next => exact commitment_suffix_quiet write quietWrite hash quietHash next before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.write_suffix_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.write_suffix_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.commitment_suffix_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.commitment_suffix_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_suffix_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_suffix_quiet
