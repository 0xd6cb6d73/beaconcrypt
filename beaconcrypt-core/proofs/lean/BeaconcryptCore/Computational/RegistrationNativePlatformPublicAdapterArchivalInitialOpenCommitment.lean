-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate
/-! The actual Beacon commitment gate preserves opaque chain payloads before entering the first-record AEAD program. Missing and mismatched hashes reject through the original source abort; no opening query occurs in those branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel (Pending kernel)
open RegistrationRecordPrimitives (Spec)
variable {Send Receive : Type}

def native (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive)
    (transcript : commitment.CommitmentTranscript) : registration.BeaconRecordCommitment :=
  ⟨agreement, ⟨⟨RawCtxInterpretedOpening.toNative (RawCtxChainInterpretation.mapOpeningChains send receive pending), transcript⟩⟩⟩

def rejected {K : Type} (agreement : agreement.BeaconAgreement) : RustM (core.result.Result (Completed K) pqxdh.BeaconAborted) := do
  let aborted ← pqxdh.beacon_abort_candidate agreement.candidate
  ok (.Err aborted)

def program (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive)
    (transcript : commitment.CommitmentTranscript) :
    OracleComp Spec (RustM (core.result.Result (Completed (RefinedRatchet Send Receive RatchetMaterial)) pqxdh.BeaconAborted)) := do
  let digest ← Spec.query (.hash transcript)
  if RegistrationBeaconRecordExecutor.commitmentMatches digest pending.context.commitment then
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program agreement pending
  else pure (rejected agreement)

theorem transcript_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    (native send receive agreement pending transcript).transcript = ok transcript := rfl

theorem supplied_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    (native send receive agreement pending transcript).supplied_commitment = ok pending.context.commitment := rfl

/-- Every actual matched commitment resumes directly to the same native AEAD capability. -/
theorem resume_true (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    (native send receive agreement pending transcript).resume true =
      .ok (.Ok (.AeadRequested (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.native send receive agreement pending))) := rfl

/-- A missing or mismatched actual commitment rejects without obtaining either private chain. -/
theorem resume_false (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    (native send receive agreement pending transcript).resume false =
      .ok (.Err ⟨agreement.candidate.server_binding.identity_key_id⟩) := rfl

/-- The full source commitment-then-AEAD branch keeps the original hash query and exact rejection or generic-kernel continuation. -/
theorem program_source (send : Send → RatchetChain) (receive : Receive → RatchetChain)
    (agreement : agreement.BeaconAgreement) (pending : Pending Send Receive) (transcript : commitment.CommitmentTranscript) :
    RegistrationBeaconRecordExecutor.program (.CommitmentRequested (native send receive agreement pending transcript)) =
      outcome (nativeCompleted (kernel send receive)) <$> program agreement pending transcript := by
  rw [RegistrationBeaconRecordExecutor.program]
  rw [transcript_source]
  simp only [RegistrationBeaconRecordExecutor.continueWith, program, map_bind]
  apply bind_congr
  intro digest
  rw [supplied_source]
  simp only
  cases matched : RegistrationBeaconRecordExecutor.commitmentMatches digest pending.context.commitment
  · rw [resume_false]
    simp only [Bool.false_eq_true, ite_false, map_pure]
    rfl
  · rw [resume_true]
    simp only [ite_true]
    exact RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program_source send receive agreement pending

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.transcript_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.transcript_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.supplied_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.supplied_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.resume_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.resume_true
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.resume_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.resume_false
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCommitment.program_source
