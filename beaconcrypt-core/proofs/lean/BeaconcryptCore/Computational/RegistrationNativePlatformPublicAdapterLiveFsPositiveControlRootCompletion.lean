-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlColdPublication
/-! An admitted actual root leaf returns presence for every literal or opaque root outcome. The executable Server completion uses that presence and the actual Server pending value, retaining the complete root cache, permanent receipt, local observations and reached H state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Every supported admitted actual root query reports presence, independently of the returned root handle value. -/
theorem root_program_present (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending))
    (supported : result ∈ support ((rootProgramH hmac index (pending, word)).run before)) :
    result.1 = true := by
  simp only [rootProgramH, StateT.run, bind_pure_comp] at supported
  have rooted := RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index _ word before.2 admitted
  dsimp only [StateT.run] at rooted
  rw [rooted] at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨actual, _member, rfl⟩ := supported
  rfl

/-- The admitted actual Server terminal program completes with its exact binding and symbolic reference, for every supported root handle. -/
theorem root_server_completed (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (candidate : pqxdh.PendingServerRegistration) (binding : session.RegistrationBinding) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
        ⟨.Server candidate binding⟩ word)).run before)) :
    ∃ ready, result.1 = .server ready ∧ ready.agreement.binding = binding ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server candidate binding⟩ word := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  have present := root_program_present hmac index ⟨.Server candidate binding⟩ word before actual admitted member
  dsimp only
  rw [present]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Actual fresh Server DH admission internally supplies the distinct fixed-prefix root-query admission and original binding. -/
theorem server_root_admission (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (nonzero : Pqxdh.dhNonZero (PqxdhRefinement.absDHs (BeaconcryptCore.Refinement.KeyAgreement.stateSecrets state))) :
    ∃ candidate : pqxdh.PendingServerRegistration,
      agreement.finish_dh {state with input := .Server control .Fresh registration binding} =
        .ok (.RootKdf ⟨.Server candidate binding⟩) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩) ∧
      candidate.server_binding = binding.server_pin.binding := by
  obtain ⟨candidate, resumed, bound, _ephemeral, _ciphertext, _identifier, _input⟩ :=
    BeaconcryptCore.Refinement.KeyAgreement.server_root_admission_refines state control registration binding nonzero
  refine ⟨candidate, resumed, ?_, bound⟩
  exact RegistrationNativePlatformPublicAdapterArchivalRootQueries.pending_admitted
    ⟨.Server candidate binding⟩
    (RegistrationNativePlatformPublicAdapterArchivalRootShape.finish_valid
      {state with input := .Server control .Fresh registration binding} _ resumed)
    _ (RegistrationNativePlatformPublicAdapterArchivalRootReference.requested _)

/-- The original controller's private KEM-suffix replacement retains actual FF32 and fixed-info root admission. -/
theorem suffix_pending_admitted (pending : agreement.RootKdfPending) (replacement : Array U8 32#usize)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending)) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request
        (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending replacement)) := by
  cases pending with
  | mk candidate =>
    cases candidate <;>
      exact ⟨(RegistrationNativePlatformPublicAdapterArchivalWordQueries.replace_prefix _ replacement).trans admitted.1,
        admitted.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_server_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_server_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.suffix_pending_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.suffix_pending_admitted
