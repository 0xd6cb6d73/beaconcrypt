-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootCompletion
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsDriver
/-! The actual Server driver executes its original journal mask before the admitted root program. Its positive-fuel root branch completes with the same symbolic word and binding, retaining the original suffix substitution and every reached observation and H-state field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
local notation "driver" => serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
  cfg.pairs cfg.publicKey cfg.challenge exposed index

/-- The original actual Server root driver completes after its journal mask without any root-value or state-purity condition. -/
theorem server_root_completed (candidate : pqxdh.PendingServerRegistration) (binding : session.RegistrationBinding)
    (word : Word) (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ driver
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
          ⟨.Server candidate binding⟩ word))).run before)) :
    ∃ ready, result.1 = .server ready ∧ ready.agreement.binding = binding ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server candidate binding⟩ word := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_program_run cfg.setup cfg.checks
    cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index
    ⟨.Server candidate binding⟩ word before] at supported
  exact root_server_completed cfg.setup.hmac index candidate binding word _ result admitted supported

/-- Every positive-fuel actual Server root branch completes with its original word and binding after the literal private suffix substitution. -/
theorem server_drive_root_completed (fuel : Nat) (candidate : pqxdh.PendingServerRegistration)
    (binding : session.RegistrationBinding) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ driver
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive (fuel + 1)
        ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩)).run before)) :
    ∃ ready, result.1 = .ok (.completed word (.server ready)) ∧ ready.agreement.binding = binding := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
    simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  obtain ⟨ready, completed, bound, _reference⟩ := server_root_completed cfg exposed index
    {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
      candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
    binding word before actual
    (suffix_pending_admitted ⟨.Server candidate binding⟩
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero admitted) member
  exact ⟨ready, congrArg (fun completion => RustM.ok
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed word completion)) completed, bound⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_drive_root_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_drive_root_completed
