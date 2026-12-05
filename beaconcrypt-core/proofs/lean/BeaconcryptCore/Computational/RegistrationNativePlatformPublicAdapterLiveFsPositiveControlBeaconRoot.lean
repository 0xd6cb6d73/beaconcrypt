-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconPhaseSteps
/-! Actual Beacon fourth-DH admission uses the retained identity and ordered original DH/KEM input. The real admitted root callback returns presence independently of the root value and retains its complete reached state. -/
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

/-- Original Beacon admission retains its exact binding, assigned id and ordered pre-clear root input, and supplies actual root-query admission internally. -/
theorem beacon_root_admission (state : agreement.AgreementState) (control : pqxdh.BeaconInitSent)
    (binding : session.CompletedRegistrationBinding) (response : agreement.ResponsePublic)
    (ciphertext : Slice U8)
    (identity : response.identity_key = control.expected_server_binding.identity_public_key)
    (nonzero : Pqxdh.dhNonZero (absDHs (KeyAgreement.stateSecrets state))) :
    ∃ candidate : pqxdh.BeaconRegistrationCandidate,
      agreement.finish_dh {state with input := .Beacon control binding response ciphertext} =
        .ok (.RootKdf ⟨.Beacon candidate binding ciphertext⟩) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩) ∧
      candidate.server_binding = control.expected_server_binding ∧ candidate.assigned_key_id = response.key_id ∧
      absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
        (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
        (absBytes state.dh4.bytes) (absBytes state.kem.bytes) := by
  obtain ⟨candidate, resumed, bound, assigned, input⟩ :=
    KeyAgreement.beacon_root_admission_refines state control binding response ciphertext identity nonzero
  refine ⟨candidate, resumed, ?_, bound, assigned, input⟩
  exact RegistrationNativePlatformPublicAdapterArchivalRootQueries.pending_admitted
    ⟨.Beacon candidate binding ciphertext⟩
    (RegistrationNativePlatformPublicAdapterArchivalRootShape.finish_valid
      {state with input := .Beacon control binding response ciphertext} _ resumed)
    _ (RegistrationNativePlatformPublicAdapterArchivalRootReference.requested _)

/-- The literal fourth Beacon resume reaches that same admitted candidate, retaining every prior running-state field. -/
theorem beacon_fourth_admitted (state : agreement.AgreementState) (control : pqxdh.BeaconInitSent)
    (binding : session.CompletedRegistrationBinding) (response : agreement.ResponsePublic)
    (ciphertext : Slice U8) (input : state.input = .Beacon control binding response ciphertext)
    (identity : response.identity_key = control.expected_server_binding.identity_public_key)
    (first : absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : absBytes state.dh3.bytes ≠ Pqxdh.zero32)
    (fourth : Array U8 32#usize) (last : absBytes fourth ≠ Pqxdh.zero32) :
    ∃ candidate : pqxdh.BeaconRegistrationCandidate,
      (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).resume (.Some fourth) =
        .ok (.RootKdf ⟨.Beacon candidate binding ciphertext⟩) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩) ∧
      candidate.server_binding = control.expected_server_binding ∧ candidate.assigned_key_id = response.key_id ∧
      absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
        (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
        (absBytes fourth) (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) := by
  let updated : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh4 := ⟨fourth⟩}
  have nonzero : Pqxdh.dhNonZero (absDHs (KeyAgreement.stateSecrets updated)) := ⟨first, second, third, last⟩
  obtain ⟨candidate, resumed, admitted, bound, assigned, rootInput⟩ :=
    beacon_root_admission updated control binding response ciphertext identity nonzero
  have kept : {updated with input := .Beacon control binding response ciphertext} = updated := by
    rw [← input]
    rfl
  have finished := (congrArg agreement.finish_dh kept).symm.trans resumed
  refine ⟨candidate, ?_, admitted, bound, assigned, rootInput⟩
  simpa only [agreement.DhPending.resume, ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok] using finished

section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- Every admitted original Beacon root program completes with its same cleared candidate, application and reference, for any actual supported root reply. -/
theorem root_beacon_completed (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (candidate : pqxdh.BeaconRegistrationCandidate) (binding : session.CompletedRegistrationBinding)
    (ciphertext : Slice U8) (word : Word) (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩))
    (supported : result ∈ support ((simulateQ (rootProgramH hmac index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
        ⟨.Beacon candidate binding ciphertext⟩ word)).run before)) :
    result.1 = .beacon ⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, binding, ciphertext,
      RegistrationNativePlatformPublicAdapterArchivalRootReference.key ⟨.Beacon candidate binding ciphertext⟩ word⟩ := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  have present := root_program_present hmac index ⟨.Beacon candidate binding ciphertext⟩ word before actual admitted member
  dsimp only
  rw [present]
  rfl

variable [AdapterSealPrimitive.Operations]
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- The actual root query retains both Beacon local layers and the same complete reached observed H state. -/
theorem beacon_root_flat_query_run (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request) (before : BState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift query)).run before =
      (fun actual => (actual.1, (before.1, actual.2))) <$> (rootProgramH cfg.setup.hmac index query).run before.2 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_run]
  simp only [beaconDriverH, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run, Functor.map_map]
  rfl

/-- The complete actual Beacon root program keeps both locals while executing its original persistent root handler once. -/
theorem beacon_root_flat_program_run (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : agreement.RootKdfPending) (word : Word) (before : BState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word))).run before =
      (fun actual => (actual.1, (before.1, actual.2))) <$>
        ((simulateQ (rootProgramH cfg.setup.hmac index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before.2) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map, StateT.run_map]
  rw [simulateQ_spec_query, beacon_root_flat_query_run, simulateQ_spec_query]
  simp only [Functor.map_map]

/-- Every supported positive-fuel actual Beacon root branch completes with the same suffix-adjusted reference and full reached effects in any fixed cell World. -/
theorem beacon_drive_root_completed (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (candidate : pqxdh.BeaconRegistrationCandidate) (binding : session.CompletedRegistrationBinding)
    (ciphertext : Slice U8) (word : Word) (before : BState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩))
    (supported : result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop (fuel + 1)
      ⟨.RootKdf ⟨.Beacon candidate binding ciphertext⟩, word⟩ before)) :
    result.1 = .ok (.completed word (.beacon
      ⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, binding, ciphertext,
        RegistrationNativePlatformPublicAdapterArchivalRootReference.key
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending
            ⟨.Beacon candidate binding ciphertext⟩ RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) word⟩)) ∧
      result.2.1 = before.1 := by
  dsimp only [beaconWordDriveRun] at supported
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
    simulateQ_map, StateT.run_map, support_map] at raw
  obtain ⟨actual, member, rfl⟩ := raw
  rw [beacon_root_flat_program_run] at member
  rw [support_map] at member
  obtain ⟨reached, rooted, rfl⟩ := member
  have complete := root_beacon_completed cfg.setup.hmac index
    {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
      candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
    binding ciphertext word before.2 reached
    (suffix_pending_admitted ⟨.Beacon candidate binding ciphertext⟩
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero admitted) rooted
  refine ⟨?_, rfl⟩
  exact congrArg (fun completion => RustM.ok
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed word completion)) complete

end Generic

section Control
variable {n : Nat}
local notation "source" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source Unit Unit)

/-- The actual saved one-time scalar supplies the fourth nonzero DH internally and reaches the same admitted original candidate with its exact ordered root bytes. -/
theorem control_beacon_fourth_word_step
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : Word) (before : BState)
    (control : pqxdh.BeaconInitSent) (binding : session.CompletedRegistrationBinding)
    (response : agreement.ResponsePublic) (ciphertext : Slice U8)
    (input : state.input = .Beacon control binding response ciphertext)
    (identity : response.identity_key = control.expected_server_binding.identity_public_key)
    (first : absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : absBytes state.dh3.bytes ≠ Pqxdh.zero32) :
    let cfg := controlRuntime initial prepared
    ∃ candidate : pqxdh.BeaconRegistrationCandidate,
      beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Dh ⟨state, .Fourth⟩, word⟩ before =
        pure (.ok ⟨.RootKdf ⟨.Beacon candidate binding ciphertext⟩, word⟩,
          ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.dh ⟨.BeaconOneTime, response.ephemeral_key⟩)}), before.2)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩) ∧
      candidate.server_binding = control.expected_server_binding ∧ candidate.assigned_key_id = response.key_id ∧
      absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
        (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord oneTime response.ephemeral_key))
        (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) := by
  dsimp only
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).request =
      .ok ⟨.BeaconOneTime, response.ephemeral_key⟩ := by
    simp only [agreement.DhPending.request, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input]
  have step := control_beacon_dh_word_step initial prepared index exposed owner oneTime world stop state word
    .Fourth ⟨.BeaconOneTime, response.ephemeral_key⟩ getter before
  obtain ⟨candidate, resumed, admitted, bound, assigned, rootInput⟩ := beacon_fourth_admitted state control binding
    response ciphertext input identity first second third
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord oneTime response.ephemeral_key)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
  refine ⟨candidate, ?_, admitted, bound, assigned, rootInput⟩
  rw [step]
  change pure (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
    ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).resume
      (.Some (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord oneTime response.ephemeral_key))), _) = _
  rw [resumed]
  rfl

/-- The actual fourth callback and original root iteration have a joint supported completion from the same reached state, retaining the pre-clear candidate fields. -/
theorem control_beacon_fourth_drive_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : Word) (before : BState)
    (control : pqxdh.BeaconInitSent) (binding : session.CompletedRegistrationBinding)
    (response : agreement.ResponsePublic) (ciphertext : Slice U8)
    (input : state.input = .Beacon control binding response ciphertext)
    (identity : response.identity_key = control.expected_server_binding.identity_public_key)
    (first : absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : absBytes state.dh3.bytes ≠ Pqxdh.zero32) :
    let cfg := controlRuntime initial prepared
    ∃ (candidate : pqxdh.BeaconRegistrationCandidate)
      (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState),
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 2
        ⟨.Dh ⟨state, .Fourth⟩, word⟩ before) ∧
      result.1 = .ok (.completed word (.beacon
        ⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, binding, ciphertext,
          RegistrationNativePlatformPublicAdapterArchivalRootReference.key
            (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending
              ⟨.Beacon candidate binding ciphertext⟩ RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) word⟩)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩) ∧
      candidate.server_binding = control.expected_server_binding ∧ candidate.assigned_key_id = response.key_id ∧
      absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
        (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
        (absBytes (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord oneTime response.ephemeral_key))
        (absBytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨candidate, step, admitted, bound, assigned, rootInput⟩ := control_beacon_fourth_word_step initial prepared
    index exposed owner oneTime world stop state word before control binding response ciphertext input identity first second third
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.dh ⟨.BeaconOneTime, response.ephemeral_key⟩)}), before.2)
  have stepped : (.ok ⟨.RootKdf ⟨.Beacon candidate binding ciphertext⟩, word⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Dh ⟨state, .Fourth⟩, word⟩ before) := by
    rw [step]
    simp only [support_pure, Set.mem_singleton_iff, middle]
  obtain ⟨result, rooted⟩ := OracleComp.support_nonempty
    (beaconWordDriveRun cfg index exposed owner oneTime world stop 1
      ⟨.RootKdf ⟨.Beacon candidate binding ciphertext⟩, word⟩ middle)
  have completed := beacon_drive_root_completed cfg index exposed owner oneTime world stop 0 candidate binding ciphertext
    word middle result admitted rooted
  refine ⟨candidate, result, ?_, completed.1, admitted, bound, assigned, rootInput⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 1 ⟨.Dh ⟨state, .Fourth⟩, word⟩
    ⟨.RootKdf ⟨.Beacon candidate binding ciphertext⟩, word⟩ before middle result
    (by intro pending impossible; cases impossible) stepped rooted

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_fourth_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_fourth_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_beacon_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_beacon_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_flat_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_flat_query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_flat_program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_root_flat_program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_drive_root_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_drive_root_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_fourth_word_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_fourth_word_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_fourth_drive_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_fourth_drive_supported
