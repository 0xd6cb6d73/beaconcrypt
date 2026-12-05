-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlInitFields
import BeaconcryptCore.Computational.RegistrationAgreementMetadata
/-! The actual opaque-Word and root-reference agreement continuations retain the original accepted registration binding on every supported branch. KEM suffix evaluation and root-input erasure affect their original fields only. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
private theorem binding_rust_map {A B : Type} (f : A → B) (r : RustM A) :
    f <$> r = (match r with | .ok value => .ok (f value) | .fail error => .fail error | .div => .div) := rfl

/-- Evaluating the original transient KEM suffix keeps exactly the same accepted binding at every actual phase. -/
theorem phase_retains_binding (binding : RegistrationAgreementExecutor.RetainedBinding)
    (word : Array U8 32#usize) (phase : agreement.AgreementEffect) :
    RegistrationAgreementExecutor.Retains binding (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase word phase) ↔ RegistrationAgreementExecutor.Retains binding phase := by
  cases phase <;> try rfl
  case RootKdf pending =>
    cases pending with
    | mk candidate => cases candidate <;> rfl

/-- Every supported actual opaque-Word step retains the accepted binding, including arbitrary optional replies and rejected paths. -/
theorem word_step_retains_binding (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (binding : RegistrationAgreementExecutor.RetainedBinding) (before after : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (prior : RegistrationAgreementExecutor.Retains binding before.skeleton)
    (supported : .ok after ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step before)) :
    RegistrationAgreementExecutor.Retains binding after.skeleton := by
  have mapped : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate (.ok after) ∈ support (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate <$> RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step before) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step_realize candidate before] at mapped
  obtain ⟨actual, member, returned⟩ := OracleComp.mem_support_map_peel _ _ mapped
  have projected : actual.1 = .ok (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate after) := by
    cases reply : actual.1 <;>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe,
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome, reply, binding_rust_map,
        RustM.ok.injEq, Prod.mk.injEq] at returned
    · exact congrArg RustM.ok returned.1.symm
    · cases returned
    · cases returned
  have original : .ok (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate after) ∈ support (RegistrationAgreementExecutor.step (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.evaluate candidate before)) := by
    apply OracleComp.support_simulateQ_run'_subset (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) _ before.word
    rw [StateT.run'_eq, support_map]
    rw [← projected]
    exact Set.mem_image_of_mem Prod.fst member
  have retained := RegistrationAgreementExecutor.step_retains binding (RegistrationAgreementExecutor.step_sound _ _ original)
    ((phase_retains_binding binding _ before.skeleton).mpr prior)
  exact (phase_retains_binding binding _ after.skeleton).mp retained

private theorem root_resume_retains_binding (binding : RegistrationAgreementExecutor.RetainedBinding)
    (pending : agreement.RootKdfPending) (word : RegistrationNativeSecretWord.Word)
    (present : Bool) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (prior : RegistrationAgreementExecutor.Retains binding (.RootKdf pending)) :
    RegistrationAgreementExecutor.Retains binding
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret roots
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word present)) := by
  cases present <;> cases pending with
  | mk candidate => cases candidate <;> trivial

/-- Every supported bounded root-reference continuation retains the SAME registration binding, including both completion roles and refusal. The mathematical interpretation reads no root value in this field law. -/
theorem reference_drive_retains_binding (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (binding : RegistrationAgreementExecutor.RetainedBinding)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) (fuel : Nat)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (prior : RegistrationAgreementExecutor.Retains binding before.skeleton)
    (supported : .ok after ∈ support (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel before)) :
    RegistrationAgreementExecutor.Retains binding
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.interpret roots after).skeleton := by
  induction fuel generalizing before after with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      support_pure, Set.mem_singleton_iff, RustM.ok.injEq] at supported
    subst after
    exact prior
  | succ fuel ih =>
    rcases before with ⟨current, word⟩
    cases current
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map] at supported
      obtain ⟨completed, member, returned⟩ := OracleComp.mem_support_map_peel _ _ supported
      obtain ⟨present, called, resumed⟩ := OracleComp.mem_support_map_peel _ _ member
      have actual : after = .completed word completed := RustM.ok.inj returned
      subst after
      rw [resumed]
      apply root_resume_retains_binding binding _ word present roots
      exact (phase_retains_binding binding _ (.RootKdf pending)).mpr prior
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
        mem_support_bind_iff] at supported
      obtain ⟨reply, called, continued⟩ := supported
      have original := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ called
      cases reply with
      | fail error => simp at continued
      | div => simp at continued
      | ok next => exact ih next after (word_step_retains_binding candidate binding _ next prior original) continued

/-- Every actual successful free Server entry retains the entire SAME authenticated binding in its returned Ready; no primitive correctness or successful-callback premise is required. -/
theorem reference_server_binding (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (word : RegistrationNativeSecretWord.Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : .ok (.completed word (.server ready)) ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)) :
    ready.agreement.binding = authenticated.binding := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission at supported
  cases started : agreement.begin_server_agreement control status authenticated with
  | fail error => rw [started] at supported; simp at supported
  | div => rw [started] at supported; simp at supported
  | ok initial =>
    rw [started] at supported
    let candidate : PqxdhKemIndCca.MlKemSharedSecret := ⟨List.replicate 32 (0 : UInt8), by simp⟩
    let roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots := fun _ => Array.repeat 32#usize 0#u8
    have retained := reference_drive_retains_binding candidate (.server authenticated.binding) roots 9
      ⟨initial, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ (.completed word (.server ready))
      (RegistrationAgreementExecutor.server_entry_retains control status authenticated initial started) supported
    exact RegistrationAgreementExecutor.RetainedBinding.server.inj retained

/-- Arbitrary actual stateful interpretation retains that SAME Server binding and the complete supported poststate. -/
theorem reference_server_interpreted_binding {State : Type}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (StateT State ProbComp))
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (word : RegistrationNativeSecretWord.Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (before after : State)
    (supported : (.ok (.completed word (.server ready)), after) ∈ support
      ((simulateQ implementation (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before)) :
    ready.agreement.binding = authenticated.binding := by
  apply reference_server_binding control status authenticated word ready
  apply OracleComp.support_simulateQ_run'_subset implementation _ before
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst supported

/-- The actual H Server driver under any SAME cell interpretation retains its accepted binding, with the original complete observations and reached state. -/
theorem server_h_binding {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (cells : QueryImpl RegistrationNativePlatformPublicAdapterLiveFsHandleWord.CellSpec ProbComp)
    (exposed : Bool) (index : Nat) (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (word : RegistrationNativeSecretWord.Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before after : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (supported : (.ok (.completed word (.server ready)), after) ∈ support (simulateQ cells
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH cfg.setup cfg.checks
        cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before))) :
    ready.agreement.binding = authenticated.binding := by
  rw [QueryImpl.simulateQ_mapStateTBase_run] at supported
  exact reference_server_interpreted_binding _ control status authenticated word ready before after supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.phase_retains_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.phase_retains_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_step_retains_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_step_retains_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_drive_retains_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_drive_retains_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_server_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_server_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_server_interpreted_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.reference_server_interpreted_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_h_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_h_binding
