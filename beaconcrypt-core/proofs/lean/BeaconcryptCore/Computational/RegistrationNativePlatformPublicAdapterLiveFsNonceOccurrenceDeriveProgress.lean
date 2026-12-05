-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceNonceSingleSeal

/-! Actual both-chain record derivation returns the next lineage position, while a known chain returns known material. The full Frames lift retains that same original reply and reached component state. These local origin/progress facts do not assume a physical owner binding or the final selected-seal count. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem cell_program_support {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec + unifSpec) A)
    (result : A) (supported : result ∈ support (simulateQ cellQueries work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, ih reply continued⟩

/-- The actual returned chain keeps its direction, advances a lineage, and cannot turn a known chain into hidden material. -/
theorem record_derive_chain_progress (chain : ChainH) (before : State n source P KemSK)
    (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive chain).run before)) :
    result.1.1.1 = chain.1 ∧
      (match chain.2 with
      | .known _ => ∃ material, result.1.2 = .known material
      | .lineage index => result.1.1 = (chain.1, .lineage (index + 1))) := by
  simp only [Component.Records.derive, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have original := cell_program_support (step chain) actual actualSupported
  rcases chain with ⟨direction, handle⟩
  cases handle with
  | known value =>
    simp only [step, mem_support_bind_iff] at original
    obtain ⟨reply, _, equal⟩ := original
    simp only [support_pure, Set.mem_singleton_iff] at equal
    subst actual
    exact ⟨rfl, ⟨_, rfl⟩⟩
  | lineage index =>
    simp only [step, mem_support_bind_iff] at original
    obtain ⟨reply, _, equal⟩ := original
    simp only [support_pure, Set.mem_singleton_iff] at equal
    subst actual
    exact ⟨rfl, rfl⟩

/-- Hidden material in the actual returned derive reply can only come from an entered lineage, whose same returned chain has advanced. -/
theorem record_derive_hidden_progress (chain : ChainH) (before : State n source P KemSK)
    (result : (ChainH × Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive chain).run before))
    (nonce : CtxNonce) (hidden : result.1.2 = .hidden nonce) :
    ∃ direction index, chain = (direction, .lineage index) ∧
      result.1.1 = (direction, .lineage (index + 1)) := by
  have progress := record_derive_chain_progress chain before result supported
  rcases chain with ⟨direction, handle⟩
  cases handle with
  | known value =>
    obtain ⟨material, known⟩ := progress.2
    rw [hidden] at known
    cases known
  | lineage index => exact ⟨direction, index, rfl, progress.2⟩

/-- The real Frames lift retains its entire original derive result, reached state and the same Frames list. -/
theorem record_frame_derive_support (chain : ChainH) (past : Frames) (before : State n source P KemSK)
    (result : ((ChainH × Slot) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.frameDerive chain).run past).run before)) :
    (result.1.1, result.2) ∈ support ((Component.Records.derive chain).run before) ∧ result.1.2 = past := by
  simp only [Component.Records.frameDerive, StateT.run_lift, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, actualSupported, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨actualSupported, rfl⟩

/-- The same hidden-material/next-position association holds at the actual full Frames and component-state boundary. -/
theorem record_frame_derive_hidden_progress (chain : ChainH) (past : Frames) (before : State n source P KemSK)
    (result : ((ChainH × Slot) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.frameDerive chain).run past).run before))
    (nonce : CtxNonce) (hidden : result.1.1.2 = .hidden nonce) :
    ∃ direction index, chain = (direction, .lineage index) ∧
      result.1.1.1 = (direction, .lineage (index + 1)) ∧ result.1.2 = past := by
  have framed := record_frame_derive_support chain past before result supported
  obtain ⟨direction, index, original, advanced⟩ := record_derive_hidden_progress chain before
    (result.1.1, result.2) framed.1 nonce hidden
  exact ⟨direction, index, original, advanced, framed.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_chain_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_chain_progress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_hidden_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_hidden_progress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_support
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_hidden_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_hidden_progress

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_chain_progress includes [support_map, mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_hidden_progress includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_chain_progress]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_support includes [mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_hidden_progress includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_frame_derive_support, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_hidden_progress]
