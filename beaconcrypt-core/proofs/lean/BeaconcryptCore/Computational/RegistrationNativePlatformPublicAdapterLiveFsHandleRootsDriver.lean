-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsObserved
/-! The actual bounded Server driver derives completion coherence at its terminating root program. All ordinary steps, native frames, refusal, failure and divergence retain their literal reached state; actual admission and cell interpretation preserve the same invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual Server root program performs its original pre-leaf mask and the same source resumption. -/
theorem server_root_program_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (simulateQ (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before =
      (simulateQ (rootProgramH setup.hmac index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run
        (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
    StateT.run_map]
  rw [server_driver_root_run setup checks representation seed selected pairs publicKey challenge exposed index (pending, word) before]

/-- Actual Server root termination derives complete state preservation and coherence of its reached completion. -/
theorem server_root_completion_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index : Nat) (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before)) :
    InvW setup.hmac result.2.2 ∧ CompletionKnown setup.hmac result.2.2.2.1 result.2.2.1.1 result.1 := by
  rw [server_root_program_run setup checks representation seed selected pairs publicKey challenge exposed index pending word before] at supported
  exact completion_inv setup.hmac index pending word
    (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) result
    (inv_mask setup.hmac before.2 prior) supported

/-- Only an actual root-completed driver result carries a newly coherent reference capability. -/
noncomputable def OutcomeKnown (hmac : PqxdhSecretInputKdf.HmacSha512) (state : StateH n source P KemSK) :
    RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome → Prop
  | .ok (.completed _ completion) => CompletionKnown hmac state.2.1 state.1.1 completion
  | _ => True

/-- The actual bounded Server driver preserves InvW and derives coherence only for its literal root-completed outcome. -/
theorem server_drive_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    InvW setup.hmac result.2.2 ∧ OutcomeKnown setup.hmac result.2.2 result.1 := by
  refine ⟨server_program_inv setup checks representation seed selected pairs publicKey challenge exposed index
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame) before result prior supported, ?_⟩
  induction fuel generalizing frame before result with
  | zero =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ True.intro
  | succ fuel ih =>
      cases phase : frame.skeleton
      case RootKdf pending =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
          simulateQ_map, StateT.run_map, support_map] at supported
        obtain ⟨actual, first, rfl⟩ := supported
        exact (server_root_completion_inv setup checks representation seed selected pairs publicKey challenge exposed index
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
            RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) frame.word before actual prior first).2
      all_goals
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
          simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
        obtain ⟨previous, first, rest⟩ := supported
        have preserved := server_program_inv setup checks representation seed selected pairs publicKey challenge exposed index
          (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)) before previous prior first
        cases reply : previous.1 with
        | ok next => exact ih next previous.2 result preserved (by simpa only [reply] using rest)
        | fail error =>
            simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
            exact rest.symm ▸ True.intro
        | div =>
            simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
            exact rest.symm ▸ True.intro

/-- Actual cell interpretation retains the complete bounded-driver invariant and completion coherence. -/
theorem server_drive_simulated_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (cells : QueryImpl CellSpec ProbComp) (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support (simulateQ cells ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before))) :
    InvW setup.hmac result.2.2 ∧ OutcomeKnown setup.hmac result.2.2 result.1 :=
  server_drive_inv setup checks representation seed selected pairs publicKey challenge exposed index fuel frame before result prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported)

/-- Actual entry admission preserves the reached invariant and derives capability coherence, including rejected and divergent entry. -/
theorem server_admission_inv {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (index fuel : Nat) (entry : RustM agreement.AgreementEffect) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK)) (prior : InvW setup.hmac before.2)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry word)).run before)) :
    InvW setup.hmac result.2.2 ∧ OutcomeKnown setup.hmac result.2.2 result.1 := by
  cases entry with
  | ok phase =>
      exact server_drive_inv setup checks representation seed selected pairs publicKey challenge exposed index fuel
        ⟨phase, word⟩ before result prior supported
  | fail error =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ ⟨prior, True.intro⟩
  | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ ⟨prior, True.intro⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_completion_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_completion_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.OutcomeKnown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.OutcomeKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_simulated_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_simulated_inv
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_admission_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_admission_inv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_drive_inv includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_completion_inv, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_program_inv]
