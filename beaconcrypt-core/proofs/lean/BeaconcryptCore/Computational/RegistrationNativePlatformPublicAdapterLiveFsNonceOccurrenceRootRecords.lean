-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootFinishLifetime

/-! Actual both-chain record derivation, sealing, writing and receive/send preserve the internal native root-table and memo invariant while retaining the real physical/kernel/Frames and optional results. Actual callback composition supplies every local invariant step internally. -/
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

/-- Actual chain derivation updates its counted lower record state without changing native root fields. -/
theorem record_derive_root_state_invariant (rootIndex : Nat) (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive chain).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Records.derive, StateT.run, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact root_state_transport rootIndex before _ held rfl rfl

/-- Actual raw sealing keeps root state while retaining the real optional ciphertext and lower charge. -/
theorem record_rawseal_root_state_invariant (rootIndex : Nat) (decode : RawDecoder) (material : RawCtxSelectedMessageKey.Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : Option CtxRomRecord × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.rawSealWord decode material context plaintext).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Records.rawSealWord, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have frames := world_root_state_invariant rootIndex _ before held actual actualSupported
  rcases actual with ⟨reply, after⟩
  cases reply <;> exact frames

/-- Actual opening retains native root state and the same current frame list on its full returned result. -/
theorem record_opening_root_state_invariant (rootIndex : Nat)
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.opening input).run past).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Records.opening, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_root_state_invariant rootIndex _ before held actual actualSupported

/-- Actual reservation/writing keeps native root state, including failed writes and the attempted-frame marker. -/
theorem record_writer_root_state_invariant (rootIndex : Nat) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.writer reserve frame).run past).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Records.writer, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact platform_root_state_invariant rootIndex _ before held actual actualSupported

/-- Every actual associated-data/refusal/seal/write branch retains the same native root state. -/
theorem record_sealing_root_state_invariant (rootIndex : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sealing decode reserve input).run past).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Records.sealing, StateT.run] at supported
  split at supported
  next admitted =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨head, headSupported, supported⟩ := supported
    have frame := record_rawseal_root_state_invariant rootIndex decode input.material _ input.context.plaintext before held head headSupported
    cases found : head.1 with
    | none =>
      simp only [found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact frame
    | some record =>
      simp only [found] at supported
      have tailFrame := record_writer_root_state_invariant rootIndex reserve _ past head.2 frame result supported
      exact tailFrame
  next refused =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact root_state_transport rootIndex before _ held rfl rfl


private theorem frame_derive_root_state (rootIndex : Nat) (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.frameDerive chain).run past).run before)) :
    RootStateInvariant rootIndex result.2 := by
  simp only [Component.Records.frameDerive, StateT.run_lift, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, actualSupported, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact record_derive_root_state_invariant rootIndex chain before held actual actualSupported

private theorem receive_label_root_state (rootIndex : Nat) (query : (Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : ((Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receiveLabels query).run past).run before)) :
    RootStateInvariant rootIndex result.2 := by
  cases query with
  | inl chain => exact frame_derive_root_state rootIndex chain past before held result supported
  | inr pending =>
    cases found : Component.Records.recordArguments pending with
    | none =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact root_state_transport rootIndex before _ held rfl rfl
    | some input =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact record_opening_root_state_invariant rootIndex input past before held actual actualSupported

private theorem send_label_root_state (rootIndex : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : ((Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sendLabels decode reserve query).run past).run before)) :
    RootStateInvariant rootIndex result.2 := by
  cases query with
  | inl chain => exact frame_derive_root_state rootIndex chain past before held result supported
  | inr pending =>
    simp only [Component.Records.sendLabels, Component.Records.sendSeal, StateT.run_map, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_sealing_root_state_invariant rootIndex decode reserve _ past before held actual actualSupported

/-- Complete actual receive retains native root state with both returned chains, optional plaintext and real frames. -/
theorem record_receive_root_state_invariant (rootIndex : Nat) (entry : Kernel) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receive entry target context).run past).run before)) :
    RootStateInvariant rootIndex result.2 :=
  framed_root_state_program Component.Records.receiveLabels rootIndex (receive_label_root_state rootIndex)
    (RawCtxChainReceive.execute entry target context) past before held result supported

/-- Complete actual send retains native root state even on None, with the same committed next kernel and attempted frames. -/
theorem record_send_root_state_invariant (rootIndex : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    RootStateInvariant rootIndex result.2 :=
  framed_root_state_program (Component.Records.sendLabels decode reserve) rootIndex (send_label_root_state rootIndex decode reserve)
    (RawCtxChainSend.execute entry context) past before held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_root_state_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.framed_root_state_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_root_state_invariant]
