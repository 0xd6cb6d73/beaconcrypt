-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceMaterialSealCount

/-! An entered actual BOTH-chain send derives from its original pending chain and commits the same returned next chain and control, including a refused ciphertext. The full derive/Frames/component-state witness is retained. These local controller facts do not replace physical publication or assume a final one-use condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private theorem send_cell_support {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec) A)
    (result : A) (supported : result ∈ support (simulateQ cellQueries work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, ih reply continued⟩

/-- Actual known-chain derivation returns both a known next chain and known material, without a byte-distinctness assumption. -/
theorem record_derive_known_next (direction : Direction) (chain : ratchet.RatchetChain)
    (before : State n source P KemSK) (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive (direction, .known chain)).run before)) :
    ∃ next material, result.1 = ((direction, .known next), .known material) := by
  simp only [Component.Records.derive, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have original := send_cell_support (step (direction, .known chain)) actual actualSupported
  simp only [step, mem_support_bind_iff] at original
  obtain ⟨reply, _, equal⟩ := original
  simp only [support_pure, Set.mem_singleton_iff] at equal
  subst actual
  exact ⟨_, _, rfl⟩

/-- Actual send retains the complete original derive witness and commits its SAME returned chain/control on every result. -/
theorem record_requested_send_derive (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
      (RawCtxChainSend.program (.requested pending))).run past).run before)) :
    ∃ head : ((ChainH × Slot) × Frames) × State n source P KemSK,
      head ∈ support (((Component.Records.frameDerive pending.request).run past).run before) ∧
      result.1.1.1.send_chain = head.1.1.1 ∧ result.1.1.1.control = pending.committed_control := by
  simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨head, headSupported, supported⟩ := supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨sealed, _, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨head, headSupported, rfl, rfl⟩

/-- The actual entered lineage send commits the next ordinal despite a later seal/write refusal. -/
theorem record_requested_send_lineage (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (direction : Direction) (index : Nat) (lineage : pending.request = (direction, .lineage index))
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
      (RawCtxChainSend.program (.requested pending))).run past).run before)) :
    result.1.1.1.send_chain = (direction, .lineage (index + 1)) ∧
      result.1.1.1.control = pending.committed_control := by
  obtain ⟨head, headSupported, committed, control⟩ :=
    record_requested_send_derive decode reserve pending past before result supported
  have original := (record_frame_derive_support pending.request past before head headSupported).1
  have progress := record_derive_chain_progress pending.request before (head.1.1, head.2) original
  rw [lineage] at progress
  exact ⟨committed.trans progress.2, control⟩

/-- The same actual known-chain send commits a known next chain, retaining every optional result and original committed control. -/
theorem record_requested_send_known_next (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (direction : Direction) (chain : ratchet.RatchetChain) (entered : pending.request = (direction, .known chain))
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
      (RawCtxChainSend.program (.requested pending))).run past).run before)) :
    ∃ next, result.1.1.1.send_chain = (direction, .known next) ∧
      result.1.1.1.control = pending.committed_control := by
  obtain ⟨head, headSupported, committed, control⟩ :=
    record_requested_send_derive decode reserve pending past before result supported
  have original := (record_frame_derive_support pending.request past before head headSupported).1
  rw [entered] at original
  obtain ⟨next, material, nextReply⟩ := record_derive_known_next direction chain before (head.1.1, head.2) original
  exact ⟨next, committed.trans (congrArg Prod.fst nextReply), control⟩

/-- The entered actual send seals with the SAME derived material, pending sequence/context and exact reached middle state. -/
theorem record_requested_send_sealing (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
      (RawCtxChainSend.program (.requested pending))).run past).run before)) :
    ∃ (head : ((ChainH × Slot) × Frames) × State n source P KemSK)
      (sealed : (Option Pqxdh.Bytes × Frames) × State n source P KemSK),
      head ∈ support (((Component.Records.frameDerive pending.request).run past).run before) ∧
      sealed ∈ support (((Component.Records.sealing decode reserve
        ⟨head.1.1.2, pending.sequence, pending.context⟩).run head.1.2).run head.2) ∧
      result = ((((RawCtxChainSend.ready pending head.1.1).advanced,
        Option.map (fun ciphertext => ⟨ciphertext, pending.context.targetId, pending.sequence⟩) sealed.1.1),
        sealed.1.2), sealed.2) := by
  simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨head, headSupported, supported⟩ := supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨wrapped, sealedSupported, supported⟩ := supported
  change wrapped ∈ support (((Component.Records.sendSeal decode reserve
    (RawCtxChainSend.ready pending head.1.1)).run head.1.2).run head.2) at sealedSupported
  simp only [Component.Records.sendSeal, StateT.run_map, support_map] at sealedSupported
  obtain ⟨sealed, sealedSupported, rfl⟩ := sealedSupported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  exact ⟨head, sealed, headSupported, sealedSupported, supported⟩

/-- The actual exhausted send program returns its whole entering kernel/Frames/state without entering derive or seal. -/
theorem record_exhausted_send_run (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext) (past : Frames) (before : State n source P KemSK) :
    (((simulateQ (Component.Records.sendLabels decode reserve)
      (RawCtxChainSend.program (.exhausted entry context))).run past).run before) =
        pure (((entry, none), past), before) := by
  simp only [RawCtxChainSend.program, simulateQ_pure, StateT.run_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_derive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_known_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_known_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_known_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_known_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_exhausted_send_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_exhausted_send_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_derive includes [mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_lineage includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_derive, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_chain_progress]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_known_next includes [support_map, mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_known_next includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_derive, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_known_next]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_sealing includes [mem_support_bind_iff, StateT.run_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_exhausted_send_run excludes [simulateQ]
