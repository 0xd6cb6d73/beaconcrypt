-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceReceivePublication

/-! The adaptive original receive driver preserves its entering sender chain across every real KDF/opening callback and full reached interpreter state. The local original-entry condition is supplied internally by admission and resume; it is not a caller certificate or a replacement for the global physical nonce count. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- The full adaptive receive program retains its original sender through arbitrary stateful callbacks. -/
theorem receive_program_sender {ι σ Send Receive Material Context Plaintext : Type}
    {target : OracleSpec ι}
    (implementation : QueryImpl (RawCtxChainReceive.ReceiveSpec Send Receive Material Context Plaintext)
      (StateT σ (OracleComp target)))
    (entry : RefinedRatchet Send Receive Material) (context : Context)
    (effect : RawCtxChainReceive.Effect Send Receive Material Context)
    (before : σ) (result : (RefinedRatchet Send Receive Material × core.option.Option Plaintext) × σ)
    (held : ReceiveEntry entry context effect)
    (supported : result ∈ support ((simulateQ implementation (RawCtxChainReceive.program effect)).run before)) :
    result.1.1.send_chain = entry.send_chain := by
  generalize depth : RawCtxChainReceive.effectRank effect = rank
  induction rank using Nat.strong_induction_on generalizing effect before with
  | h rank ih =>
    cases effect with
    | rejected original saved =>
      simp only [RawCtxChainReceive.program, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact congrArg RefinedRatchet.send_chain held.1
    | openRequested pending =>
      simp only [RawCtxChainReceive.program, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff] at supported
      obtain ⟨middle, _, returned⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at returned
      subst result
      exact (normal_receive_finish_sender pending middle.1).trans
        (congrArg RefinedRatchet.send_chain held.1)
    | kdfRequested pending =>
      simp only [RawCtxChainReceive.program, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨middle, _, continued⟩ := supported
      exact ih _ (depth ▸ RawCtxChainReceive.normalResume_rank pending middle.1)
        _ middle.2 (receive_resume_entry_frame entry context pending middle.1 held) continued rfl

private theorem raw_receive_begin_entry {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context)
    (effect : RawCtxChainReceive.Effect Send Receive Material Context)
    (begun : RawCtxChainReceive.beginReceive entry target context = ok effect) :
    ReceiveEntry entry context effect := by
  unfold RawCtxChainReceive.beginReceive at begun
  simp only [Bind.bind, Aeneas.Std.bind] at begun
  repeat' split at begun
  all_goals simp_all [RawCtxChainReceive.rejected, ReceiveEntry]
  all_goals subst effect
  all_goals simp

/-- Actual admission internally supplies the original-entry condition through every rejection, cached and future branch. -/
theorem normal_receive_begin_entry {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (target : Std.U64) (context : Context) :
    ReceiveEntry entry context (RawCtxChainReceive.normalBegin entry target context) :=
  raw_receive_begin_entry entry target context _ (RawCtxChainReceive.normalBegin_exact entry target context)

/-- Every whole original receive preserves its entering sender, with the local admission condition discharged internally. -/
theorem receive_execute_sender {ι σ Send Receive Material Context Plaintext : Type}
    {target : OracleSpec ι}
    (implementation : QueryImpl (RawCtxChainReceive.ReceiveSpec Send Receive Material Context Plaintext)
      (StateT σ (OracleComp target)))
    (entry : RefinedRatchet Send Receive Material) (sequence : Std.U64) (context : Context)
    (before : σ) (result : (RefinedRatchet Send Receive Material × core.option.Option Plaintext) × σ)
    (supported : result ∈ support ((simulateQ implementation
      (RawCtxChainReceive.execute entry sequence context)).run before)) :
    result.1.1.send_chain = entry.send_chain :=
  receive_program_sender implementation entry context _ before result
    (normal_receive_begin_entry entry sequence context) supported

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The actual fixed-world/source receive retains the same sender and the ENTIRE reached Frames/Word/source result. -/
theorem evaluated_receive_sender {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.receive entry sequence context).run past).run before))).run ctx)) :
    result.1.1.1.1.send_chain = entry.send_chain := by
  have transported : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (Component.Aux.interpret
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key
        kdf world stop direction ordinal Component.Records.receiveLabels)
          (RawCtxChainReceive.execute entry sequence context)).run ((past, before), ctx)) := by
    rw [Component.Aux.program_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact receive_execute_sender (Component.Aux.interpret
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key
    kdf world stop direction ordinal Component.Records.receiveLabels)
    entry sequence context ((past, before), ctx) _ transported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_program_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_program_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_begin_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_begin_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_execute_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_execute_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_receive_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_receive_sender

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_program_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_finish_sender, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_resume_entry_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_begin_entry includes [BeaconcryptCore.Computational.RawCtxChainReceive.normalBegin_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_execute_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_program_sender, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_begin_entry]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.evaluated_receive_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_execute_sender, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run]
