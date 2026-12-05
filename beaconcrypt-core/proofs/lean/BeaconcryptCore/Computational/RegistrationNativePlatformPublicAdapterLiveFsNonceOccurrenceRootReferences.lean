-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootSource

/-! The actual reference resume and driver preserve the SAME word in their Server/Beacon reference keys. Downstream interpretation retains the complete Rust outcome and separate interpreter state. These are literal reference-association laws, without one-use, injectivity or nonce-exclusion assumptions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Completion)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Outcome)

/-- Either successful role reference stores the SAME supplied word; rejection stores no reference. -/
def CompletionReferenceWord (word : Word) : Completion → Prop
  | .rejected _ => True
  | .server ready => ready.reference.word = word
  | .beacon ready => ready.reference.word = word

/-- Native completion is unchanged; reference completion keeps its own returned word. -/
def OutcomeReferenceWord : Outcome → Prop
  | .native _ => True
  | .completed word completion => CompletionReferenceWord word completion

/-- Successful original resume writes exactly the supplied word into either role's reference key. -/
theorem root_resume_reference_word (pending : agreement.RootKdfPending) (word : Word) (present : Bool) :
    CompletionReferenceWord word
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word present) := by
  cases candidate : pending.candidate <;> cases present <;>
    simp only [CompletionReferenceWord, RegistrationNativePlatformPublicAdapterArchivalRootReference.resume, candidate,
      Bool.false_eq_true, ite_false, ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReference.key,
      RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key]

private theorem lifted_program_support {I J B : Type} {original : OracleSpec I} {target : OracleSpec J}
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

/-- Every completed original driver outcome carries its SAME actual word in the returned reference. -/
theorem root_driver_reference_word (fuel : Nat) (frame : Frame) (outcome : Outcome)
    (supported : RustM.ok outcome ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)) :
    OutcomeReferenceWord outcome := by
  induction fuel generalizing frame outcome with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      support_pure, Set.mem_singleton_iff] at supported
    cases supported
    trivial
  | succ fuel ih =>
    cases skeleton : frame.skeleton
    case RootKdf original =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        support_map] at supported
      obtain ⟨completion, completionSupported, returned⟩ := supported
      have originalSupport := lifted_program_support
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift _ completion completionSupported
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, support_map] at originalSupport
      obtain ⟨present, _, rfl⟩ := originalSupport
      cases returned
      exact root_resume_reference_word (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) frame.word present
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, skeleton,
        mem_support_bind_iff] at supported
      obtain ⟨actual, _, continued⟩ := supported
      cases actual with
      | fail error =>
        simp only [support_pure, Set.mem_singleton_iff] at continued
        cases continued
      | div =>
        simp only [support_pure, Set.mem_singleton_iff] at continued
        cases continued
      | ok next => exact ih next outcome continued

/-- The Server reference projection is associated with the actual completed driver word. -/
theorem root_driver_server_reference (fuel : Nat) (frame : Frame) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (supported : RustM.ok (.completed word (.server ready)) ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)) :
    ready.reference.word = word :=
  root_driver_reference_word fuel frame (.completed word (.server ready)) supported

/-- The Beacon reference projection keeps the same completed driver word and actual returned data. -/
theorem root_driver_beacon_reference (fuel : Nat) (frame : Frame) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (supported : RustM.ok (.completed word (.beacon ready)) ∈ support
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)) :
    ready.reference.word = word :=
  root_driver_reference_word fuel frame (.completed word (.beacon ready)) supported

/-- Full stateful interpretation keeps the SAME original successful outcome, not a selected marginal. -/
theorem interpreted_root_driver_reference_word {I S : Type} {spec : OracleSpec I}
    (implementation : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT S (OracleComp spec)))
    (fuel : Nat) (frame : Frame) (before : S) (outcome : Outcome) (after : S)
    (supported : (RustM.ok outcome, after) ∈ support ((simulateQ implementation
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)) :
    OutcomeReferenceWord outcome :=
  root_driver_reference_word fuel frame outcome
    (interpreted_full_result_support implementation _ before (RustM.ok outcome, after) supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.CompletionReferenceWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.CompletionReferenceWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OutcomeReferenceWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OutcomeReferenceWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_reference_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_server_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_server_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_beacon_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_beacon_reference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_root_driver_reference_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_root_driver_reference_word

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.CompletionReferenceWord excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.OutcomeReferenceWord excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_reference_word excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_resume_reference_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_server_reference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_beacon_reference includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_root_driver_reference_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_driver_reference_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.interpreted_full_result_support]
