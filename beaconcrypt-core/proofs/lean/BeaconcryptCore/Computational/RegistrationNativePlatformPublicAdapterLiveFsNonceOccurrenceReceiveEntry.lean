-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceCellStepOrigin

/-! The actual receive resume retains the same original kernel and context through rejected, staged-KDF and opening effects. Its public exact normalizer equality supplies the successful raw branch internally, without a caller origin certificate. This local intermediate-effect invariant retains every real RustM branch; final kernel send-chain preservation and the global nonce count remain downstream obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- Each real receive effect carries the SAME original entry kernel and context. -/
def ReceiveEntry {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context) :
    RawCtxChainReceive.Effect Send Receive Material Context → Prop
  | .rejected original saved => original = entry ∧ saved = context
  | .kdfRequested pending => pending.entry = entry ∧ pending.context = context
  | .openRequested pending => pending.entry = entry ∧ pending.context = context

private theorem raw_receive_resume_entry {Send Receive Material Context : Type}
    (pending : RawCtxChainReceive.Kdf Send Receive Material Context) (reply : Receive × Material)
    (effect : RawCtxChainReceive.Effect Send Receive Material Context)
    (resumed : RawCtxChainReceive.resume pending (ok reply) = ok effect) :
    ReceiveEntry pending.entry pending.context effect := by
  unfold RawCtxChainReceive.resume at resumed
  simp only [Bind.bind, Aeneas.Std.bind] at resumed
  repeat' split at resumed
  all_goals simp_all [RawCtxChainReceive.rejected, ReceiveEntry]
  all_goals subst effect
  all_goals simp

/-- The actual public total normalizer internally supplies SAME entry/context for the complete returned effect. -/
theorem normal_receive_resume_entry {Send Receive Material Context : Type}
    (pending : RawCtxChainReceive.Kdf Send Receive Material Context) (reply : Receive × Material) :
    ReceiveEntry pending.entry pending.context (RawCtxChainReceive.normalResume pending reply) :=
  raw_receive_resume_entry pending reply (RawCtxChainReceive.normalResume pending reply)
    (RawCtxChainReceive.normalResume_exact pending reply)

/-- The actual KDF continuation transports an already held local entry condition through its SAME returned effect. -/
theorem receive_resume_entry_frame {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context)
    (pending : RawCtxChainReceive.Kdf Send Receive Material Context) (reply : Receive × Material)
    (held : ReceiveEntry entry context (.kdfRequested pending)) :
    ReceiveEntry entry context (RawCtxChainReceive.normalResume pending reply) := by
  change pending.entry = entry ∧ pending.context = context at held
  have actual := normal_receive_resume_entry pending reply
  simpa only [held.1, held.2] using actual

/-- The actual rejected receive program returns the entire original entry and interpreter state. -/
theorem receive_rejected_program_run {ι σ Send Receive Material Context Plaintext : Type}
    {target : OracleSpec ι}
    (implementation : QueryImpl (RawCtxChainReceive.ReceiveSpec Send Receive Material Context Plaintext)
      (StateT σ (OracleComp target)))
    (entry : RefinedRatchet Send Receive Material) (context : Context) (before : σ) :
    (simulateQ implementation (RawCtxChainReceive.program (.rejected entry context))).run before =
      pure ((entry, core.option.Option.None), before) := by
  simp only [RawCtxChainReceive.program, simulateQ_pure, StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ReceiveEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ReceiveEntry
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_resume_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_resume_entry
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_resume_entry_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_resume_entry_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_rejected_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_rejected_program_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ReceiveEntry excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_resume_entry includes [BeaconcryptCore.Computational.RawCtxChainReceive.normalResume_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_resume_entry_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_receive_resume_entry]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_rejected_program_run includes [simulateQ]
