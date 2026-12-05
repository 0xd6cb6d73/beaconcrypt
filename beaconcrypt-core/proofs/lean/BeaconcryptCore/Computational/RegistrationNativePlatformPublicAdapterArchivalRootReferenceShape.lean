-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
/-! An actual fresh agreement cannot bypass the root-reference boundary and return a valued native Server completion. This source-support invariant covers every failed or unfinished path and uses the existing actual Word-step predecessor theorem. It is the syntactic admission seam for a reference-only Current.retain interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec Frame Outcome oldLift drive)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds (BeforeRoot)

def NoServer (frame : Frame) : Prop := ∀ accepted, frame.skeleton ≠ .ServerComplete accepted

def Safe : RustM Outcome → Prop
  | .ok (.native frame) => NoServer frame
  | _ => True

private theorem old_support {Value : Type} (work : OracleComp Old Value) (value : Value)
    (supported : value ∈ support (simulateQ oldLift work)) : value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure reply => exact supported
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, oldLift, mem_support_bind_iff] at supported
    obtain ⟨reply, _called, continued⟩ := supported
    rw [mem_support_bind_iff]
    exact ⟨reply, by trivial, ih reply continued⟩

private theorem step_safe (before after : Frame) (early : BeforeRoot before) (prior : NoServer before)
    (supported : .ok after ∈ support (simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step before))) :
    NoServer after := by
  intro accepted finished
  have edge := RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.word_predecessor
    (List.Vector.replicate 32 0) before after accepted finished (old_support _ _ supported)
  cases edge with
  | inl origin =>
    obtain ⟨pending, same⟩ := origin
    simp only [BeforeRoot, same] at early
  | inr same => exact prior accepted same

/-- Every supported reference driver outcome from an actual noncompleted input is either unfinished/rejected/failed or a reference completion; it never returns a valued native Server agreement. -/
theorem drive_safe (fuel : Nat) (frame : Frame) (prior : NoServer frame)
    (result : RustM Outcome) (supported : result ∈ support (drive fuel frame)) : Safe result := by
  induction fuel generalizing frame result with
  | zero =>
    simp only [drive, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | succ fuel ih =>
    cases phase : frame.skeleton
    case RootKdf pending =>
      simp only [drive, phase, support_map, Set.mem_image] at supported
      obtain ⟨completion, _called, rfl⟩ := supported
      trivial
    all_goals
      simp only [drive, phase, mem_support_bind_iff] at supported
      obtain ⟨next, called, continued⟩ := supported
      cases next with
      | ok after => exact ih after (step_safe frame after (by simp only [BeforeRoot, phase]) prior called) result continued
      | fail error =>
        simp only [mem_support_pure_iff] at continued
        cases continued
        trivial
      | div =>
        simp only [mem_support_pure_iff] at continued
        cases continued
        trivial

/-- Literal actual Server admission starts before every root reply and cannot bypass reference completion on any replay status or optional execution path. -/
theorem server_safe (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (result : RustM Outcome)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)) :
    Safe result := by
  cases status
  all_goals
    dsimp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
      agreement.begin_server_agreement, pqxdh.validate_registration_status, core.result.Result.is_err,
      registration.AuthenticatedInit.into_parts, agreement.AgreementState.new,
      ratchet.RatchetChain.from_bytes, bind_tc_ok] at supported
    exact drive_safe 9 _ (fun accepted impossible => by cases impossible) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape.drive_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape.drive_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape.server_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape.server_safe
