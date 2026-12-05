-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKernel
import BeaconcryptCore.Computational.RawCtxChainSend

/-! Local selected-cell positions and the original send controller's committed result. These facts keep every actual reply and state; global ownership and nonce exclusion are separate obligations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhJointKdfGame
open RawCtxSelectedMessageKey (Slot)

/-- An entered directional cell always returns the next ordinal, with the complete callback state. -/
theorem lineage_run {ι State : Type} {target : OracleSpec ι}
    (impl : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec) (StateT State (OracleComp target)))
    (direction : Direction) (index : Nat) (before : State) :
    (simulateQ impl (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step (direction, .lineage index))).run before = (do
      let result ← (impl (.inl (.step direction index))).run before
      pure (((direction, .lineage (index + 1)), result.1), result.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]

/-- The returned position differs from the entering position on every supported entered step. -/
theorem lineage_advances {ι State : Type} {target : OracleSpec ι}
    (impl : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec) (StateT State (OracleComp target)))
    (direction : Direction) (index : Nat) (before : State)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) × State)
    (supported : result ∈ support ((simulateQ impl (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step (direction, .lineage index))).run before)) :
    result.1.1 = (direction, .lineage (index + 1)) ∧
      result.1.1 ≠ (direction, .lineage index) := by
  rw [lineage_run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, supported⟩ := supported
  have equal : (((direction, .lineage (index + 1)), reply.1), reply.2) = result := by
    simp only [support_pure, Set.mem_singleton_iff] at supported
    exact supported.symm
  subst result
  refine ⟨rfl, ?_⟩
  intro same
  have ordinal : index + 1 = index := by simpa using congrArg Prod.snd same
  omega

/-- Only the selected direction and index can return a hidden slot. Known-byte aliases stay known. -/
theorem hidden_position (source : FixedHkdfSha512NoSaltSource) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (target : Nat) (lineage : Direction) (index : Nat)
    (nonce : CtxRomAuth.CtxNonce)
    (hidden : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotAt source world direction target lineage index = .hidden nonce) :
    lineage = direction ∧ index = target := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotAt at hidden
  split at hidden
  next same =>
    refine ⟨same, ?_⟩
    unfold RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt at hidden
    split at hidden
    next equal => exact equal
    next => contradiction
  next => contradiction

/-- The original send AST commits both the returned chain and control even when sealing refuses. -/
theorem send_commits {ι State Send Receive Material Context Output : Type}
    {target : OracleSpec ι}
    (impl : QueryImpl (RawCtxChainSend.SendSpec Send Receive Material Context Output)
      (StateT State (OracleComp target)))
    (pending : RawCtxChainSend.Kdf Send Receive Material Context) (before : State)
    (result : (RefinedRatchet Send Receive Material × Option Output) × State)
    (supported : result ∈ support
      ((simulateQ impl (RawCtxChainSend.program (.requested pending))).run before)) :
    ∃ reply afterKdf,
      (reply, afterKdf) ∈ support ((impl (.inl pending.request)).run before) ∧
      result.1.1.send_chain = reply.1 ∧
      result.1.1.control = pending.committed_control := by
  simp only [RawCtxChainSend.program, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure] at supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨kdfResult, kdfSupported, supported⟩ := supported
  rw [mem_support_bind_iff] at supported
  obtain ⟨sealResult, _, supported⟩ := supported
  have equal : (((RawCtxChainSend.ready pending kdfResult.1).advanced, sealResult.1),
      sealResult.2) = result := by
    simpa only [support_pure, Set.mem_singleton_iff] using supported.symm
  subst result
  exact ⟨kdfResult.1, kdfResult.2, kdfSupported, rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_advances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_advances

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.hidden_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.hidden_position

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_commits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_commits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_advances includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lineage_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.hidden_position excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.implementation,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_commits includes [
  BeaconcryptCore.Computational.RawCtxChainSend.program,
  BeaconcryptCore.Computational.RawCtxChainSend.ready]
