-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceServerOrdinary
/-! A successful actual Server driver completion identifies one exact new root receipt and the retained symbolic reference. The ordinary source prefix cannot add another receipt or observation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {I Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (index : Nat)

def ServerReceipt (before after : List (Option Handle) × StateH n source P KemSK) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) : Prop :=
  ∃ (entry : WordReadH n source P KemSK) (handle : Handle),
    after.2.1.2.2 = before.2.1.2.2 ++ [entry] ∧
    after.1 = before.1 ++ [some handle] ∧ entry.word = word ∧ entry.reply = some handle ∧
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted entry.original ∧
    ready.reference = RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key entry.original entry.word ∧
    after.2.1.1.roots ready.reference = handle

theorem server_root_receipt (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before))
    (completed : result.1 = .server ready) : ServerReceipt before result.2 word ready := by
  rw [server_root_program_run setup checks representation seed selected pairs publicKey challenge exposed index pending word before] at supported
  obtain ⟨handle, admitted, reference, appended, observed, installed⟩ :=
    completion_server_receipt setup.hmac index pending word
      (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) result ready supported completed
  refine ⟨⟨(maskNativeH before.2.1.1, before.2.1.2.1),
      RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending, word, some handle⟩,
    handle, appended, observed, rfl, rfl, admitted, ?_, installed⟩
  simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReference.key] using reference

theorem server_drive_receipt (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK)) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before))
    (completed : result.1 = .ok (.completed word (.server ready))) : ServerReceipt before result.2 word ready := by
  induction fuel generalizing frame before result with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at completed
  | succ fuel ih =>
    cases phase : frame.skeleton
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
        simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, first, rfl⟩ := supported
      simp only [RustM.ok.injEq, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed.injEq] at completed
      have received := server_root_receipt setup checks representation seed selected pairs publicKey challenge exposed index
        (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending pending
          RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) frame.word before actual ready first completed.2
      simpa only [completed.1] using received
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨previous, first, rest⟩ := supported
      have preserved := server_old_program_frame setup checks representation seed selected pairs publicKey challenge exposed index
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame) before previous first
      cases reply : previous.1 with
      | ok next =>
        have received := ih next previous.2 result (by simpa only [reply] using rest) completed
        simpa only [ServerReceipt, preserved.1, preserved.2.reads] using received
      | fail error =>
        simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        simp [rest] at completed
      | div =>
        simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
        simp [rest] at completed


theorem server_admission_receipt (fuel : Nat) (entry : RustM agreement.AgreementEffect) (initialWord word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : result ∈ support ((simulateQ
      (serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission fuel entry initialWord)).run before))
    (completed : result.1 = .ok (.completed word (.server ready))) : ServerReceipt before result.2 word ready := by
  cases entry with
  | ok phase =>
    exact server_drive_receipt setup checks representation seed selected pairs publicKey challenge exposed index fuel
      ⟨phase, initialWord⟩ before result word ready supported completed
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at completed
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    simp [supported] at completed


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ServerReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ServerReceipt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_root_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_root_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_drive_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_drive_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_admission_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.server_admission_receipt
