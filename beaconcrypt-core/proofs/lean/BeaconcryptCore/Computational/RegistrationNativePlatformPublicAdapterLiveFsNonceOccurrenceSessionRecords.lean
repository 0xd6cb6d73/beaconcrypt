-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionFinishLifetime

/-! Actual both-chain record derivation, sealing, writing and receive/send preserve the internal session/provider condition while retaining the real physical/kernel/Frames and optional results. Actual callback composition supplies every local invariant step internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}

/-- Actual callback preservation lifts through full Frames and component state without dropping either result coordinate. -/
theorem framed_atom_session_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT Frames (ServiceM n source P KemSK)))
    (steps : ∀ query past before, AtomSessionInvariant before → ∀ result,
      result ∈ support (((implementation query).run past).run before) → AtomSessionInvariant result.2)
    (work : OracleComp spec A) (past : Frames) (before : State n source P KemSK)
    (held : AtomSessionInvariant before) (result : (A × Frames) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ implementation work).run past).run before)) :
    AtomSessionInvariant result.2 := by
  induction work using OracleComp.inductionOn generalizing past before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, nextPast⟩, reached⟩, queried, continued⟩ := supported
    exact ih reply nextPast reached (steps query past before held ((reply, nextPast), reached) queried) result continued

/-- Actual chain derivation updates its counted lower record state without changing sessions and provider lifetime. -/
theorem record_derive_atom_session_invariant (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive chain).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.Records.derive, StateT.run, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact held

/-- Actual raw sealing keeps session invariant while retaining the real optional ciphertext and lower charge. -/
theorem record_rawseal_atom_session_invariant (decode : RawDecoder) (material : RawCtxSelectedMessageKey.Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : Option CtxRomRecord × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.rawSealWord decode material context plaintext).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.Records.rawSealWord, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have frames := world_atom_session_invariant _ before held actual actualSupported
  rcases actual with ⟨reply, after⟩
  cases reply <;> exact frames

/-- Actual opening retains session invariant and the same current frame list on its full returned result. -/
theorem record_opening_atom_session_invariant
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.opening input).run past).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.Records.opening, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_atom_session_invariant _ before held actual actualSupported

/-- Actual reservation/writing keeps session invariant, including failed writes and the attempted-frame marker. -/
theorem record_writer_atom_session_invariant (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.writer reserve frame).run past).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.Records.writer, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact platform_atom_session_invariant _ before held actual actualSupported

/-- Every actual associated-data/refusal/seal/write branch retains the same session invariant. -/
theorem record_sealing_atom_session_invariant (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sealing decode reserve input).run past).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.Records.sealing, StateT.run] at supported
  split at supported
  next admitted =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨head, headSupported, supported⟩ := supported
    have frame := record_rawseal_atom_session_invariant decode input.material _ input.context.plaintext before held head headSupported
    cases found : head.1 with
    | none =>
      simp only [found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact frame
    | some record =>
      simp only [found] at supported
      have tailFrame := record_writer_atom_session_invariant reserve _ past head.2 frame result supported
      exact tailFrame
  next refused =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held


private theorem frame_derive_atom_session (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.frameDerive chain).run past).run before)) :
    AtomSessionInvariant result.2 := by
  simp only [Component.Records.frameDerive, StateT.run_lift, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, actualSupported, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact record_derive_atom_session_invariant chain before held actual actualSupported

private theorem receive_label_atom_session (query : (Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receiveLabels query).run past).run before)) :
    AtomSessionInvariant result.2 := by
  cases query with
  | inl chain => exact frame_derive_atom_session chain past before held result supported
  | inr pending =>
    cases found : Component.Records.recordArguments pending with
    | none =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | some input =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact record_opening_atom_session_invariant input past before held actual actualSupported

private theorem send_label_atom_session (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sendLabels decode reserve query).run past).run before)) :
    AtomSessionInvariant result.2 := by
  cases query with
  | inl chain => exact frame_derive_atom_session chain past before held result supported
  | inr pending =>
    simp only [Component.Records.sendLabels, Component.Records.sendSeal, StateT.run_map, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_sealing_atom_session_invariant decode reserve _ past before held actual actualSupported

/-- Complete actual receive retains session invariant with both returned chains, optional plaintext and real frames. -/
theorem record_receive_atom_session_invariant (entry : Kernel) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receive entry target context).run past).run before)) :
    AtomSessionInvariant result.2 :=
  framed_atom_session_program Component.Records.receiveLabels receive_label_atom_session
    (RawCtxChainReceive.execute entry target context) past before held result supported

/-- Complete actual send retains session invariant even on None, with the same committed next kernel and attempted frames. -/
theorem record_send_atom_session_invariant (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    AtomSessionInvariant result.2 :=
  framed_atom_session_program (Component.Records.sendLabels decode reserve) (send_label_atom_session decode reserve)
    (RawCtxChainSend.execute entry context) past before held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_atom_session_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_atom_session_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_atom_session_program includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_atom_session_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_atom_session_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_atom_session_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_atom_session_invariant]
