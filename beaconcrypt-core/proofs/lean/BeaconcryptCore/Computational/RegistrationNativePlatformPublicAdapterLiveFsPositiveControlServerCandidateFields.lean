-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconSelection
/-! Original Server admission retains its actual encapsulation ciphertext and all candidate metadata. Actual reference completion clears only the root preimage; these strengthened local exports keep that same metadata attached to the original H support and reached state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
attribute [local irreducible] agreement.finish_dh

/-- The actual fresh Server admission preserves its original ciphertext, ephemeral key, registration identity and ordered DH/KEM input while deriving root-query admission internally. -/
theorem server_root_admission_metadata (state : agreement.AgreementState) (control : pqxdh.ServerState)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (nonzero : Pqxdh.dhNonZero (absDHs (KeyAgreement.stateSecrets state))) :
    ∃ candidate : pqxdh.PendingServerRegistration,
      agreement.finish_dh {state with input := .Server control .Fresh registration binding} =
        .ok (.RootKdf ⟨.Server candidate binding⟩) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩) ∧
      candidate.server_binding = binding.server_pin.binding ∧
      candidate.ephemeral_public_key = state.ephemeral_public_key ∧
      candidate.kem_ciphertext = state.kem_ciphertext ∧
      absBytes candidate.registration_id.bytes = (absVerified registration).rid ∧
      absBytes candidate.root_key_input.bytes =
        Pqxdh.pqxdhIKM (absBytes state.dh1.bytes) (absBytes state.dh2.bytes)
          (absBytes state.dh3.bytes) (absBytes state.dh4.bytes) (absBytes state.kem.bytes) := by
  obtain ⟨candidate, resumed, bound, ephemeral, ciphertext, identifier, input⟩ :=
    KeyAgreement.server_root_admission_refines state control registration binding nonzero
  refine ⟨candidate, resumed, ?_, bound, ephemeral, ciphertext, identifier, input⟩
  exact RegistrationNativePlatformPublicAdapterArchivalRootQueries.pending_admitted
    ⟨.Server candidate binding⟩
    (RegistrationNativePlatformPublicAdapterArchivalRootShape.finish_valid
      {state with input := .Server control .Fresh registration binding} _ resumed)
    _ (RegistrationNativePlatformPublicAdapterArchivalRootReference.requested _)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The same actual admitted root result retains the entire original Server candidate except its explicitly cleared root input, together with its original binding and reference. -/
theorem root_server_candidate_completed (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (candidate : pqxdh.PendingServerRegistration) (binding : session.RegistrationBinding) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
        ⟨.Server candidate binding⟩ word)).run before)) :
    ∃ ready, result.1 = .server ready ∧ ready.agreement.binding = binding ∧
      ready.agreement.pending = {candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server candidate binding⟩ word := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  have present := root_program_present hmac index ⟨.Server candidate binding⟩ word before actual admitted member
  dsimp only
  rw [present]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

section Runtime
variable {E I : Type} {base : OracleSpec I} [AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
local notation "driver" => serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
  cfg.pairs cfg.publicKey cfg.challenge exposed index

/-- The same root driver journal and full actual result preserve all pending metadata at the original root-completion boundary. -/
theorem server_root_candidate_completed (candidate : pqxdh.PendingServerRegistration)
    (binding : session.RegistrationBinding) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ driver
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
          ⟨.Server candidate binding⟩ word))).run before)) :
    ∃ ready, result.1 = .server ready ∧ ready.agreement.binding = binding ∧
      ready.agreement.pending = {candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server candidate binding⟩ word := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_program_run cfg.setup cfg.checks
    cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index
    ⟨.Server candidate binding⟩ word before] at supported
  exact root_server_candidate_completed cfg.setup.hmac index candidate binding word _ result admitted supported

/-- Any positive-fuel actual root branch preserves the full pending metadata while clearing only the root input, after its literal original suffix substitution. -/
theorem server_drive_candidate_completed (fuel : Nat) (candidate : pqxdh.PendingServerRegistration)
    (binding : session.RegistrationBinding) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ driver
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive (fuel + 1)
        ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩)).run before)) :
    ∃ ready, result.1 = .ok (.completed word (.server ready)) ∧ ready.agreement.binding = binding ∧
      ready.agreement.pending = {candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
          candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩} binding⟩ word := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
    simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  obtain ⟨ready, completed, bound, pending, reference⟩ := server_root_candidate_completed cfg exposed index
    {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
      candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
    binding word before actual
    (suffix_pending_admitted ⟨.Server candidate binding⟩
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero admitted) member
  exact ⟨ready, congrArg (fun completion => RustM.ok
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed word completion)) completed,
    bound, pending, reference⟩

end Runtime

section Control
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- The same actual fourth Server DH result enters its admitted candidate with the original encapsulation ciphertext and ephemeral key still attached to the complete reached state. -/
theorem control_fourth_metadata_step
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (first : absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : absBytes state.dh3.bytes ≠ Pqxdh.zero32)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame ×
      (List (Option Handle) × StateH n control Unit Unit))
    (supported : result ∈ support (wordStepRun (controlRuntime initial prepared) exposed index world stop
      ⟨.Dh ⟨state, .Fourth⟩, word⟩ before)) :
    ∃ candidate : pqxdh.PendingServerRegistration,
      result.1 = .ok ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩ ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩) ∧
      candidate.server_binding = binding.server_pin.binding ∧
      candidate.kem_ciphertext = state.kem_ciphertext ∧
      candidate.ephemeral_public_key = state.ephemeral_public_key ∧
      absBytes candidate.registration_id.bytes = (absVerified registration).rid ∧
      absBytes candidate.root_key_input.bytes =
        Pqxdh.pqxdhIKM (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
          (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
            scalar registration.beacon_one_time_public_key))
          (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧ result.2.1 = before.1 := by
  let fourth := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
    scalar registration.beacon_one_time_public_key
  let updated : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh4 := ⟨fourth⟩}
  have nonzero : Pqxdh.dhNonZero (absDHs (KeyAgreement.stateSecrets updated)) :=
    ⟨first, second, third, RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _⟩
  obtain ⟨candidate, resumed, admitted, bound, ephemeral, ciphertext, identifier, rootInput⟩ :=
    server_root_admission_metadata updated server registration binding nonzero
  have kept : {updated with input := .Server server .Fresh registration binding} = updated := by
    rw [← input]
    rfl
  have finished := (congrArg agreement.finish_dh kept).symm.trans resumed
  have continuation : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).resume (.Some fourth) =
        .ok (.RootKdf ⟨.Server candidate binding⟩) := by
    simpa only [agreement.DhPending.resume, ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok] using finished
  have facts := control_dh_step initial prepared exposed index world stop state word server .Fresh registration binding
    input scalar .Fourth before stored result supported
  change result.1 = RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
    ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).resume (.Some fourth)) ∧ _ at facts
  exact ⟨candidate, facts.1.trans
    (congrArg (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word) continuation),
    admitted, bound, ciphertext, ephemeral, identifier, rootInput, facts.2⟩

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_admission_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_admission_metadata
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_server_candidate_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_server_candidate_completed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_candidate_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_candidate_completed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_drive_candidate_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_drive_candidate_completed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_metadata_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_metadata_step
