-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootInvariant
import BeaconcryptCore.Computational.RegistrationAgreementMetadata

/-! Symbolic KEM words do not change the role and binding carried by the real agreement stages. These local facts retain the original getter/resume branches and show that a server-role decapsulation getter supplies None. They do not assert nonce exclusion or a caller role certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame Spec step continueWith advance zero)
open RegistrationNativePlatformPublicAdapterArchivalCandidateFrame (setKem)
open RegistrationAgreementExecutor (RetainedBinding Retains inputBinding candidateBinding)

private theorem continue_success {Input : Type} (getter : RustM Input)
    (next : Input → OracleComp Spec (RustM Frame)) (final : Frame)
    (supported : RustM.ok final ∈ support (continueWith getter next)) :
    ∃ input, getter = .ok input ∧ RustM.ok final ∈ support (next input) := by
  cases getter with
  | fail error =>
    simp only [continueWith, support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | div =>
    simp only [continueWith, support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | ok input => exact ⟨input, rfl, supported⟩

private theorem advance_success (word : Word) (resumed : RustM agreement.AgreementEffect) (final : Frame)
    (supported : RustM.ok final ∈ support (pure (advance word resumed) : OracleComp Spec (RustM Frame))) :
    resumed = .ok final.skeleton := by
  simp only [support_pure, Set.mem_singleton_iff] at supported
  cases resumed with
  | fail error => cases supported
  | div => cases supported
  | ok phase =>
    cases supported
    rfl

/-- Every successful symbolic-word step retains the SAME role binding of its entering native skeleton. -/
theorem word_step_retains (binding : RetainedBinding) (frame final : Frame)
    (held : Retains binding frame.skeleton)
    (supported : RustM.ok final ∈ support (step frame)) :
    Retains binding final.skeleton := by
  rcases frame with ⟨skeleton, word⟩
  cases skeleton with
  | ConvertPublic original =>
    obtain ⟨request, requested, called⟩ := continue_success _ _ final supported
    rw [mem_support_bind_iff] at called
    obtain ⟨reply, _, returned⟩ := called
    have resumed := advance_success word _ final returned
    exact RegistrationAgreementExecutor.step_retains binding
      (.convertPublic ⟨setKem original.state zero⟩ request reply final.skeleton requested resumed) held
  | ConvertSecret original =>
    change RustM.ok final ∈ support (do
      let reply ← (Spec.query (.convertSecret .LocalIdentity, word) : OracleComp Spec Bool)
      pure (advance word ((⟨setKem original.state zero⟩ : agreement.SecretConversionPending).resume reply))) at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨reply, _, returned⟩ := supported
    have resumed := advance_success word _ final returned
    exact RegistrationAgreementExecutor.step_retains binding
      (.convertSecret ⟨setKem original.state zero⟩ .LocalIdentity reply final.skeleton rfl resumed) held
  | GenerateEphemeral original =>
    change RustM.ok final ∈ support (do
      let reply ← (Spec.query (.generate .ServerEphemeral, word) :
        OracleComp Spec (core.option.Option (Array U8 32#usize)))
      pure (advance word ((⟨setKem original.state zero⟩ : agreement.EphemeralPending).resume reply))) at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨reply, _, returned⟩ := supported
    have resumed := advance_success word _ final returned
    exact RegistrationAgreementExecutor.step_retains binding
      (.generate ⟨setKem original.state zero⟩ .ServerEphemeral reply final.skeleton rfl resumed) held
  | Encapsulate original =>
    obtain ⟨request, requested, called⟩ := continue_success _ _ final supported
    rw [mem_support_bind_iff] at called
    obtain ⟨reply, _, returned⟩ := called
    cases reply with
    | none =>
      have resumed := advance_success word _ final returned
      exact RegistrationAgreementExecutor.step_retains binding
        (.encapsulate ⟨setKem original.state zero⟩ request .None final.skeleton requested resumed) held
    | some actual =>
      rcases actual with ⟨ciphertext, actualWord⟩
      have resumed := advance_success actualWord _ final returned
      exact RegistrationAgreementExecutor.step_retains binding
        (.encapsulate ⟨setKem original.state zero⟩ request (.Some (ciphertext, zero)) final.skeleton requested resumed) held
  | Decapsulate original =>
    obtain ⟨request, requested, called⟩ := continue_success _ _ final supported
    rw [mem_support_bind_iff] at called
    obtain ⟨reply, _, returned⟩ := called
    cases reply with
    | none =>
      have resumed := advance_success word _ final returned
      exact RegistrationAgreementExecutor.step_retains binding
        (.decapsulate ⟨setKem original.state zero⟩ request .None final.skeleton requested resumed) held
    | some actualWord =>
      have resumed := advance_success actualWord _ final returned
      exact RegistrationAgreementExecutor.step_retains binding
        (.decapsulate ⟨setKem original.state zero⟩ request (.Some zero) final.skeleton requested resumed) held
  | Dh original =>
    obtain ⟨request, requested, called⟩ := continue_success _ _ final supported
    rw [mem_support_bind_iff] at called
    obtain ⟨reply, _, returned⟩ := called
    have resumed := advance_success word _ final returned
    exact RegistrationAgreementExecutor.step_retains binding
      (.dh ⟨setKem original.state zero, original.position⟩ request reply final.skeleton requested resumed) held
  | RootKdf original =>
    obtain ⟨request, requested, called⟩ := continue_success _ _ final supported
    rw [mem_support_bind_iff] at called
    obtain ⟨reply, _, returned⟩ := called
    have resumed := advance_success word _ final returned
    apply RegistrationAgreementExecutor.step_retains binding
      (.root (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original zero)
        request reply final.skeleton requested resumed)
    cases candidate : original.candidate <;>
      simpa only [Retains, RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending,
        RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.candidate, candidate, candidateBinding] using held
  | Rejected aborted =>
    simp only [step, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact held
  | ServerComplete completed =>
    simp only [step, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact held
  | BeaconComplete completed =>
    simp only [step, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact held

/-- A server binding in a decapsulation stage forces the actual getter's absent request. -/
theorem server_decapsulation_absent (binding : session.RegistrationBinding)
    (pending : agreement.DecapsulationPending)
    (held : Retains (.server binding) (.Decapsulate pending)) :
    pending.ciphertext = .ok .None := by
  cases input : pending.state.input with
  | Server control status registration originalBinding =>
    simp only [agreement.DecapsulationPending.ciphertext, input]
  | Beacon control originalBinding response application =>
    simp only [Retains, input, inputBinding] at held
    cases held

/-- The actual native server entry supplies its retained role binding internally before word compilation. -/
theorem server_entry_binding (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (phase : agreement.AgreementEffect)
    (entered : agreement.begin_server_agreement control status authenticated = .ok phase) :
    Retains (.server authenticated.binding) phase :=
  RegistrationAgreementExecutor.server_entry_retains control status authenticated phase entered

/-- The actual native Beacon entry supplies its distinct retained role binding internally. -/
theorem beacon_entry_binding (authenticated : registration.AuthenticatedResponse)
    (phase : agreement.AgreementEffect) (entered : agreement.begin_beacon_agreement authenticated = .ok phase) :
    Retains (.beacon authenticated.binding) phase :=
  RegistrationAgreementExecutor.beacon_entry_retains authenticated phase entered
/-- A reference completion retains exactly its actual role-specific binding; rejection installs none. -/
def RootCompletionRetains (binding : RetainedBinding) :
    RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion → Prop
  | .rejected _ => True
  | .server ready => RetainedBinding.server ready.agreement.binding = binding
  | .beacon ready => RetainedBinding.beacon ready.binding = binding

/-- The full driver result retains its native frame or its actual role-specific reference completion. -/
def RootOutcomeRetains (binding : RetainedBinding) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome → Prop
  | .native frame => Retains binding frame.skeleton
  | .completed _ completion => RootCompletionRetains binding completion

/-- Original reference resume keeps the actual candidate binding on BOTH presence branches. -/
theorem root_resume_binding (binding : RetainedBinding) (pending : agreement.RootKdfPending)
    (word : Word) (present : Bool) (held : candidateBinding pending.candidate = binding) :
    RootCompletionRetains binding
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word present) := by
  cases candidate : pending.candidate <;> cases present <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, candidate,
      Bool.false_eq_true, ite_false, ite_true, RootCompletionRetains]
  all_goals simpa only [candidateBinding, candidate] using held

private theorem simulated_support {I J B : Type} {original : OracleSpec I} {target : OracleSpec J}
    (implementation : QueryImpl original (OracleComp target)) (work : OracleComp original B) (result : B)
    (supported : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, ih reply continued⟩

/-- The actual root-reference driver preserves role metadata through every native or completed branch. -/
theorem root_driver_binding (binding : RetainedBinding) (fuel : Nat) (frame : Frame)
    (held : Retains binding frame.skeleton)
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : RustM.ok outcome ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)) :
    RootOutcomeRetains binding outcome := by
  induction fuel generalizing frame outcome with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact held
  | succ fuel ih =>
    cases skeleton : frame.skeleton
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        support_map] at supported
      obtain ⟨completion, completionSupported, returned⟩ := supported
      have originalSupport := simulated_support
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift _ completion completionSupported
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, support_map] at originalSupport
      obtain ⟨present, _, rfl⟩ := originalSupport
      cases returned
      apply root_resume_binding
      cases candidate : original.candidate <;>
        simpa only [Retains, skeleton, RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending,
          RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.candidate, candidate, candidateBinding] using held
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        mem_support_bind_iff] at supported
      obtain ⟨actual, actualSupported, continued⟩ := supported
      cases actual with
      | fail error =>
        simp only [support_pure, Set.mem_singleton_iff] at continued
        cases continued
      | div =>
        simp only [support_pure, Set.mem_singleton_iff] at continued
        cases continued
      | ok next =>
        exact ih next (word_step_retains binding frame next held
          (simulated_support RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
            (step frame) (.ok next) actualSupported)) outcome continued

/-- Original server entry and its literal nine-step driver internally supply the completed role metadata. -/
theorem root_server_entry_binding (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : RustM.ok outcome ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)) :
    RootOutcomeRetains (.server authenticated.binding) outcome := by
  cases entered : agreement.begin_server_agreement control status authenticated with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered] at supported
    exact root_driver_binding _ 9
      ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩
      (server_entry_binding control status authenticated phase entered) outcome supported

/-- Original Beacon entry retains its own completed binding through the SAME literal driver. -/
theorem root_beacon_entry_binding (authenticated : registration.AuthenticatedResponse)
    (outcome : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (supported : RustM.ok outcome ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)) :
    RootOutcomeRetains (.beacon authenticated.binding) outcome := by
  cases entered : agreement.begin_beacon_agreement authenticated with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
  | ok phase =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission, entered] at supported
    exact root_driver_binding _ 9
      ⟨phase, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩
      (beacon_entry_binding authenticated phase entered) outcome supported

/-- Interpreting the actual word step preserves its SAME successful Frame and complete extra state. -/
theorem interpreted_word_step_binding {S J : Type} {target : OracleSpec J}
    (implementation : QueryImpl Spec (StateT S (OracleComp target))) (binding : RetainedBinding)
    (frame final : Frame) (held : Retains binding frame.skeleton) (before : S)
    (result : RustM Frame × S)
    (supported : result ∈ support ((simulateQ implementation (step frame)).run before))
    (successful : result.1 = .ok final) : Retains binding final.skeleton := by
  have original := interpreted_full_result_support implementation (step frame) before result supported
  rw [successful] at original
  exact word_step_retains binding frame final held original
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_step_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_step_retains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_decapsulation_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_decapsulation_absent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_entry_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_entry_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootCompletionRetains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootCompletionRetains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootOutcomeRetains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootOutcomeRetains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_binding

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_step_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_step_binding

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_step_retains includes [BeaconcryptCore.Computational.RegistrationAgreementExecutor.step_retains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_decapsulation_absent excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_binding includes [BeaconcryptCore.Computational.RegistrationAgreementExecutor.server_entry_retains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_entry_binding includes [BeaconcryptCore.Computational.RegistrationAgreementExecutor.beacon_entry_retains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootCompletionRetains excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootOutcomeRetains excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_binding excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_binding includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_step_retains, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_binding]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_server_entry_binding includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_binding, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_entry_binding]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_beacon_entry_binding includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_binding, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_entry_binding]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_word_step_binding includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_step_retains]
