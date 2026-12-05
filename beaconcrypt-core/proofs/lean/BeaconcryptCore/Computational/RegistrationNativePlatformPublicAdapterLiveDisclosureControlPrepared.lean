-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion
import BeaconcryptCore.Computational.RegistrationNativeResponseCandidate
/-! Actual successful source admission retains its own checked candidate preparation, binding and application. Its allocation facts follow from that preparation, rather than a supplied candidate-counter equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared
open BeaconcryptCore.Refinement
theorem prepared (control : pqxdh.ServerState) (current : session.ServerAuthenticationPin)
    (availability : pqxdh.KeyIdAvailability) (agreement : agreement.ServerAgreement) (application : Slice Std.U8)
    (initial : registration.ServerInitialKdf)
    (actual : RegistrationAd.ServerAdmission control current availability agreement application initial) :
    pqxdh.server_prepare_commit control agreement.pending current.binding availability = .ok (.Ok initial.candidate) ∧
      initial.binding.server_pin = agreement.binding.server_pin ∧ initial.application = application := by
  obtain ⟨pending, digest, began, resumed⟩ := actual
  obtain ⟨actualInitial, expected, candidate, app, _digest, _consistent⟩ :=
    RegistrationAd.server_digest_completes_binding pending digest
  have same : actualInitial = initial := core.result.Result.Ok.inj (RustM.ok.inj (expected.symm.trans resumed))
  subst actualInitial
  have origin := RegistrationAd.server_ad_origin control current availability agreement application pending began
  obtain ⟨completed, completion, sameBinding, _consistent, _candidate⟩ :=
    RegistrationAd.server_ad_resume_binding pending digest initial resumed
  obtain ⟨expectedBinding, expectedRun, samePin, _initHash, _identity, _hash, _ad⟩ :=
    SessionBinding.complete_refines pending.binding digest
  have equal : expectedBinding = completed := RustM.ok.inj (expectedRun.symm.trans completion)
  refine ⟨?_, ?_, app.trans origin.2.2.1⟩
  · simpa only [candidate] using origin.2.2.2
  · rw [sameBinding, ← equal, samePin, origin.2.1]

/-- The successor and peer identifier belong to the very candidate obtained by actual source admission. -/
theorem allocation (control : pqxdh.ServerState) (current : session.ServerAuthenticationPin)
    (availability : pqxdh.KeyIdAvailability) (agreement : agreement.ServerAgreement) (application : Slice U8)
    (initial : registration.ServerInitialKdf)
    (actual : RegistrationAd.ServerAdmission control current availability agreement application initial) :
    initial.candidate.previous_state = control ∧ initial.candidate.next_state.last_key_id = initial.candidate.key_id ∧
      pqxdh.server_next_key_id control = .ok (.Ok initial.candidate.key_id) :=
  PeerOwnership.prepared_candidate_allocation control agreement.pending current.binding availability initial.candidate
    (prepared control current availability agreement application initial actual).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared.prepared
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared.allocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared.allocation
