-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformRecordTrace
import BeaconcryptCore.Computational.RegistrationSeedKernel
import BeaconcryptCore.Refinement.RegistrationPublication
/-! Actual stateful first-record traces supply their consumed sequence-one kernel, and the existing source seed constructor identifies its full counters/chains/cache. No static writer or post-installation kernel equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth
open BeaconcryptCore.Refinement
open RegistrationRecords
open RegistrationNativePlatformRecordTrace (Trace Seal Hash Write)
variable {S :Type} {implementation :QueryImpl RegistrationRecordPrimitives.Spec (StateT S ProbComp)}
variable {sealing :Seal S} {hash :Hash S} {write :Write S}
variable {initial :registration.ServerInitialKdf} {completed :registration.ServerResponseHash} {before after :S}

/-- Arbitrary actual source allocation/hash/write effects preserve the consumed sequence-one kernel in the reached signing state. -/
theorem trace_kernel (trace :Trace implementation sealing hash write initial completed before after) :
    completed.kernel=trace.aead.pending.seal.advanced :=by
  have aeadResumed:=trace.aeadResumed
  cases aeadReply:trace.aeadReply with
  | none=>
    simp only [aeadReply,registration.ServerRecordAead.resume,RecordEffects.seal_aead_missing_exact,
      bind_tc_ok,pqxdh.server_abort_candidate] at aeadResumed
    cases aeadResumed
  | some pair=>
    obtain ⟨next,resumed,_,sealEq,_⟩:=server_aead_reply_refines trace.aead pair.1 pair.2
    rw [aeadReply] at aeadResumed
    have nextEq:next=trace.commitmentState:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using resumed.symm.trans aeadResumed
    have hashResumed:=trace.hashResumed
    cases hashReply:trace.digestReply with
    | none=>
      simp only [hashReply,registration.ServerRecordCommitment.resume,RecordEffects.seal_commitment_missing_exact,
        bind_tc_ok,pqxdh.server_abort_candidate] at hashResumed
      cases hashResumed
    | some digest=>
      obtain ⟨writer,resumed,_,writerSeal,_⟩:=server_commitment_reply_refines trace.commitmentState digest
      rw [hashReply] at hashResumed
      have writerEq:writer=trace.writer:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using resumed.symm.trans hashResumed
      obtain ⟨result,resumed,retained⟩:=RegistrationPublication.server_seal_retention_refines trace.writer trace.writeReply
      have resultEq:result=.Ok completed:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using resumed.symm.trans trace.writeResumed
      rw [resultEq] at retained
      exact retained.2.2.1.trans (congrArg (fun value=>value.advanced)
        ((writerEq ▸writerSeal).trans (nextEq ▸sealEq)))

/-- The same two actual source KDF replies identify the entire returned post-initial kernel with the existing seed kernel. -/
theorem trace_seed (trace :Trace implementation sealing hash write initial completed before after)
    (control :pqxdh.ServerState) (pin :session.ServerAuthenticationPin) (availability :pqxdh.KeyIdAvailability)
    (agreement :agreement.ServerAgreement) (application :Slice U8)
    (began :RegistrationAd.ServerAdmission control pin availability agreement application initial)
    (left key :PqxdhSecretInputKdf.RootOutput) (seed :PqxdhRecordLiftSeed.Seed)
    (nonce :PqxdhFullSecretInputKdf.NonceOutput)
    (initialReply:trace.initialReply=.Some (RawCtxSelectedInitialConstructor.response64 (left++seed.2)))
    (ratchetReply:trace.ratchetReply=.Some (RawCtxKdfRequestTable.fullResponse (RawCtxKdfRequestTable.assemble (key,seed.1,nonce)))) :
    PqxdhRecordLiftSeed.serverKernel seed=.ok completed.kernel :=by
  obtain ⟨ratchet,aead,initialRun,ratchetRun,kernel⟩:=RegistrationSeedKernel.server_seed_parts
    control pin availability agreement application initial began left key seed nonce
  have initialResumed:=trace.initialResumed
  rw [initialReply] at initialResumed
  have ratchetEq:ratchet=trace.ratchet:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using initialRun.symm.trans initialResumed
  have ratchetResumed:=trace.ratchetResumed
  rw [ratchetReply,←ratchetEq] at ratchetResumed
  have aeadEq:aead=trace.aead:=by simpa only [RustM.ok.injEq,core.result.Result.Ok.injEq] using ratchetRun.symm.trans ratchetResumed
  rw [kernel,aeadEq,trace_kernel trace]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth.trace_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth.trace_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth.trace_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerBirth.trace_seed
