-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial
import BeaconcryptCore.Computational.PqxdhServerAuthNegativeControl
/-! Exact source preparation for successful control completion. Current-pin and pending-binding equalities are local functional cuts, to be derived from the actual initialized Accept/Build path; they are not a whole-source or security premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletionBegin
open BeaconcryptCore.Refinement

/-- The actual source completion passes all original gates under its exact current pin and unoccupied live identifier. -/
theorem begin (control : pqxdh.ServerState) (current : session.ServerAuthenticationPin)
    (accepted : agreement.ServerAgreement) (application : Slice U8)
    (one : application.val.length = 1) (below : control.last_key_id ≠ core.num.U64.MAX)
    (pin : accepted.binding.server_pin = current)
    (binding : accepted.pending.server_binding = current.binding) :
    ∃ pending, registration.begin_server_completion control current .Available accepted application = .ok (.Ok pending) ∧
      pending.application = application ∧ pending.binding = accepted.binding := by
  have empty : core.slice.Slice.is_empty application = .ok false := by
    simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
      Slice.len, one]
    rfl
  have owner : accepted.binding.matches_server current = .ok true := by
    rw [SessionBinding.matches_server_refines]
    simp only [pin, SessionBinding.sameServerPin, and_self, decide_true]
  obtain ⟨candidate, prepared⟩ := PqxdhServerAuthNegativeControl.prepare_commit_some control accepted.pending current.binding below
    (congrArg pqxdh.ServerBinding.identity_key_id binding) (congrArg pqxdh.ServerBinding.identity_public_key binding)
  obtain ⟨pending, began, _candidate, sameBinding, _root, sameApplication, _input⟩ :=
    RegistrationAd.server_preparation_selects_exact_ad control current .Available accepted application candidate empty owner prepared
  exact ⟨pending, began, sameApplication, sameBinding⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletionBegin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletionBegin.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletionBegin.begin
