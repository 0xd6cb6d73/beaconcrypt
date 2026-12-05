-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPredecessor
/-! An actual fresh Beacon agreement cannot bypass the root-reference boundary and return a valued native Beacon completion. This source-support invariant covers every failed or unfinished path and uses the existing actual Word-step predecessor theorem. It is the syntactic admission seam for a reference-only Current.retain interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old Spec Frame Outcome oldLift drive)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBounds (BeforeRoot)

def NoBeacon (frame : Frame) : Prop := ∀ accepted, frame.skeleton ≠ .BeaconComplete accepted

def Safe : RustM Outcome → Prop
  | .ok (.native frame) => NoBeacon frame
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

private theorem step_safe (before after : Frame) (early : BeforeRoot before) (prior : NoBeacon before)
    (supported : .ok after ∈ support (simulateQ oldLift (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step before))) :
    NoBeacon after := by
  intro accepted finished
  have edge := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPredecessor.word_predecessor
    (List.Vector.replicate 32 0) before after accepted finished (old_support _ _ supported)
  cases edge with
  | inl origin =>
    obtain ⟨pending, same⟩ := origin
    simp only [BeforeRoot, same] at early
  | inr same => exact prior accepted same

/-- Every supported reference driver outcome from an actual noncompleted input is either unfinished/rejected/failed or a reference completion; it never returns a valued native Beacon agreement. -/
theorem drive_safe (fuel : Nat) (frame : Frame) (prior : NoBeacon frame)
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

/-- Literal actual Beacon identity/binding admission cannot bypass root-reference completion on any source reply path. -/
theorem beacon_safe (authenticated : registration.AuthenticatedResponse) (result : RustM Outcome)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)) :
    Safe result := by
  by_cases identifier : authenticated.control.expected_server_binding.identity_key_id.val =
    authenticated.binding.server_pin.binding.identity_key_id.val
  all_goals by_cases publicKey : PqxdhRefinement.absBytes authenticated.control.expected_server_binding.identity_public_key =
    PqxdhRefinement.absBytes authenticated.binding.server_pin.binding.identity_public_key
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission,
    agreement.begin_beacon_agreement, registration.AuthenticatedResponse.into_parts,
    pqxdh.BeaconInitSent.impl.expected_server_binding, session.CompletedRegistrationBinding.impl.server_pin,
    session.ServerAuthenticationPin.impl.binding, core.Array.Insts.CoreCmpPartialEqArray.ne,
    PqxdhRefinement.array_eq_abs, pqxdh.beacon_abort_init,
    agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, identifier, publicKey] at supported
  all_goals
    have reached := (OracleComp.canReturn_iff_mem_support _ _).mp supported
    refine drive_safe 9 _ ?_ result reached
  all_goals intro accepted impossible; cases impossible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.drive_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.drive_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.beacon_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.beacon_safe
