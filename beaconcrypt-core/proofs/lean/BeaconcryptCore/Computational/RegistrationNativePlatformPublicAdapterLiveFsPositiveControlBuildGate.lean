-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildService
/-! The original completion admission retains the actual current pin, pending Server binding, allocation and one-byte application. Small pure controller equations expose its public candidate before the AD hash; the actual initialized frontend must derive these local data equalities from the same returned reference token. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- Original zero control allocates the first live identifier, one. -/
theorem next_key_zero : pqxdh.server_next_key_id ⟨0#u64⟩ = .ok (.Ok 1#u64) := by
  rfl

/-- Original commit preparation copies these public fields into its candidate after successful allocation. -/
def completionCandidate (current : pqxdh.ServerState) (next : U64)
    (pending : pqxdh.PendingServerRegistration) (binding : pqxdh.ServerBinding) : pqxdh.ServerRegistrationCandidate :=
  ⟨current, ⟨next⟩, next, pending.beacon_identity_public_key, binding.identity_public_key,
    binding.identity_key_id, pending.ephemeral_public_key, pending.kem_ciphertext⟩

/-- Matching actual pending binding and the original allocated identifier determine the exact original candidate. -/
theorem prepare_candidate_at (current : pqxdh.ServerState) (next : U64)
    (pending : pqxdh.PendingServerRegistration) (binding : pqxdh.ServerBinding)
    (same : pending.server_binding = binding)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok next)) :
    pqxdh.server_prepare_commit current pending binding .Available =
      .ok (.Ok (completionCandidate current next pending binding)) := by
  simp [pqxdh.server_prepare_commit, same, PqxdhRefinement.array_eq_abs, allocated, completionCandidate]

/-- The actual vacant lookup derives successful public AD admission with its exact allocated candidate and unchanged binding/application. -/
theorem lookup_resume_admitted (current : pqxdh.ServerState) (next : U64)
    (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (one : application.val.length = 1)
    (samePin : ready.agreement.binding.server_pin = pin)
    (sameBinding : ready.agreement.pending.server_binding = pin.binding)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok next)) :
    ∃ pending : RegistrationBoundKeySchedule.PublicAd,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume
        ⟨current, pin, ready, application, next⟩ false = .ok (.Ok pending) ∧
      pending.candidate = completionCandidate current next ready.agreement.pending pin.binding ∧
      pending.binding = ready.agreement.binding ∧ pending.application = application := by
  have nonempty : core.slice.Slice.is_empty application = .ok false := by
    simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length,
      Slice.len, one]
    rfl
  have owner : ready.agreement.binding.matches_server pin = .ok true := by
    rw [SessionBinding.matches_server_refines]
    simp only [samePin, SessionBinding.sameServerPin, and_self, decide_true]
  obtain ⟨pending, returned, candidate, binding, _root, applicationEq, _input⟩ :=
    RegistrationAd.server_preparation_selects_exact_ad current pin .Available
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) application
      (completionCandidate current next ready.agreement.pending pin.binding) nonempty owner
      (prepare_candidate_at current next ready.agreement.pending pin.binding sameBinding allocated)
  refine ⟨RegistrationBoundKeySchedule.publicAd pending, ?_, candidate, binding, applicationEq⟩
  change (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
    registration.begin_server_completion current pin .Available
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots ready) application) = _
  rw [returned]
  rfl

/-- Every actual AD digest reply produces the original public initializer with its exact candidate, application and whole Server pin. -/
theorem initial_resume_admitted (pending : RegistrationBoundKeySchedule.PublicAd)
    (digest : Array U8 64#usize) :
    ∃ initial : RegistrationBoundKeySchedule.PublicInitial,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending (.Some digest) = .ok (.Ok initial) ∧
      initial.candidate = pending.candidate ∧ initial.application = pending.application ∧
      initial.binding.server_pin = pending.binding.server_pin := by
  obtain ⟨binding, completed, fields⟩ := SessionBinding.complete_refines pending.binding digest
  refine ⟨⟨pending.candidate, binding, pending.application⟩, ?_, rfl, rfl, fields.1⟩
  have initialized (candidate : pqxdh.ServerRegistrationCandidate) (bytes : Array U8 32#usize) :
      pqxdh.concrete.start_server_candidate_ratchet_kdf candidate bytes =
        .ok (PqxdhInitialRatchetComplementarity.serverPending bytes) := by
    simpa only [pqxdh.concrete.start_server_candidate_ratchet_kdf,
      pqxdh.ServerRegistrationCandidate.ratchet_initialization, pqxdh.concrete.start_server_ratchet_kdf,
      PqxdhInitialRatchetComplementarity.serverPending] using pqxdh.concrete.start_server_ratchet_kdf_exact bytes
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume,
    RegistrationBoundKeySchedule.restoreAd, registration.ServerAdHash.resume,
    ratchet.RatchetChain.as_bytes, initialized, completed, bind_tc_ok,
    RawCtxMaterialInterpretation.rust_map_ok, RegistrationPublicationKernelErasure.mapOk,
    RegistrationBoundKeySchedule.publicInitial]

/-- The original allocated lookup retains the same token and all public fields before occupancy and hashing. -/
theorem lookup_begin_at (current : pqxdh.ServerState) (next : U64)
    (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (allocated : pqxdh.server_next_key_id current = .ok (.Ok next)) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin current pin ready application =
      .ok (.Ok ⟨current, pin, ready, application, next⟩) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin, allocated, bind_tc_ok]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.next_key_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.next_key_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completionCandidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.completionCandidate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_candidate_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_candidate_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lookup_resume_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lookup_resume_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_resume_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_resume_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lookup_begin_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.lookup_begin_at
