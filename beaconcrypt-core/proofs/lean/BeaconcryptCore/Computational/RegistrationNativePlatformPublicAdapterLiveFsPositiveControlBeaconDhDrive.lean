-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconRoot
/-! The original ordered Beacon DH iterations and root completion retain the same saved private scalars and running state. Their joint support carries the exact pre-clear candidate transcript, cleared completion and original suffix-adjusted reference. -/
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord)
local notation "source" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] agreement.finish_dh
variable {n : Nat}
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source Unit Unit)

/-- Filling only the original remaining ordered DH slots keeps every other actual running-state field. -/
noncomputable def beaconTailState (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (response : agreement.ResponsePublic)
    (position : agreement.DhPosition) (state : agreement.AgreementState) : agreement.AgreementState :=
  let next := RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  match position with
  | .Fourth => {next with dh4 := ⟨dhWord oneTime response.ephemeral_key⟩}
  | .Third => {next with dh3 := ⟨dhWord owner.prekeyScalar response.ephemeral_key⟩, dh4 := ⟨dhWord oneTime response.ephemeral_key⟩}
  | .Second =>
    {next with
      dh2 := ⟨dhWord owner.identitySeed response.ephemeral_key⟩
      dh3 := ⟨dhWord owner.prekeyScalar response.ephemeral_key⟩
      dh4 := ⟨dhWord oneTime response.ephemeral_key⟩}
  | .First =>
    {next with
      dh1 := ⟨dhWord owner.prekeyScalar state.remote_identity⟩
      dh2 := ⟨dhWord owner.identitySeed response.ephemeral_key⟩
      dh3 := ⟨dhWord owner.prekeyScalar response.ephemeral_key⟩
      dh4 := ⟨dhWord oneTime response.ephemeral_key⟩}

/-- The actual successful outcome retains the same pre-clear candidate and full original ordered transcript; this is output data of the composed support proof. -/
def BeaconCandidateResult (state : agreement.AgreementState) (control : pqxdh.BeaconInitSent)
    (binding : session.CompletedRegistrationBinding) (response : agreement.ResponsePublic)
    (ciphertext : Slice U8) (word : Word)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome) : Prop :=
  ∃ candidate : pqxdh.BeaconRegistrationCandidate,
    result = .ok (.completed word (.beacon
      ⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, binding, ciphertext,
        RegistrationNativePlatformPublicAdapterArchivalRootReference.key
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending
            ⟨.Beacon candidate binding ciphertext⟩ RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) word⟩)) ∧
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Beacon candidate binding ciphertext⟩) ∧
    candidate.server_binding = control.expected_server_binding ∧ candidate.assigned_key_id = response.key_id ∧
    absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
      (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
      (absBytes state.dh4.bytes) (absBytes state.kem.bytes)

/-- The actual fourth-DH and root iterations retain their joint complete support witness and same ordered candidate metadata. -/
theorem control_beacon_fourth_metadata_drive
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
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 2
        ⟨.Dh ⟨state, .Fourth⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .Fourth state) control binding response ciphertext word result.1 := by
  dsimp only
  obtain ⟨candidate, result, member, complete, admitted, bound, assigned, rootInput⟩ :=
    control_beacon_fourth_drive_supported initial prepared index exposed owner oneTime world stop state word before
      control binding response ciphertext input identity first second third
  exact ⟨result, member, candidate, complete, admitted, bound, assigned, rootInput⟩

/-- The actual third DH uses its saved prekey and continues from its own journal/H state to the same original candidate completion. -/
theorem control_beacon_third_metadata_drive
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
    (second : absBytes state.dh2.bytes ≠ Pqxdh.zero32) :
    let cfg := controlRuntime initial prepared
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 3
        ⟨.Dh ⟨state, .Third⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .Third state) control binding response ciphertext word result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let next : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh3 := ⟨dhWord owner.prekeyScalar response.ephemeral_key⟩}
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.dh ⟨.BeaconPrekey, response.ephemeral_key⟩)}), before.2)
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Third⟩ : agreement.DhPending).request =
      .ok ⟨.BeaconPrekey, response.ephemeral_key⟩ := by
    simp only [agreement.DhPending.request, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input]
  have callback := control_beacon_dh_word_step initial prepared index exposed owner oneTime world stop state word
    .Third ⟨.BeaconPrekey, response.ephemeral_key⟩ getter before
  have step : (.ok ⟨.Dh ⟨next, .Fourth⟩, word⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Dh ⟨state, .Third⟩, word⟩ before) := by
    rw [callback]
    change ((.ok ⟨.Dh ⟨next, .Fourth⟩, word⟩, middle) : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState) ∈
      support (pure (.ok ⟨.Dh ⟨next, .Fourth⟩, word⟩, middle) : ProbComp (RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState))
    simp only [support_pure, Set.mem_singleton_iff]
  obtain ⟨result, tail, metadata⟩ := control_beacon_fourth_metadata_drive initial prepared index exposed owner oneTime world stop
    next word middle control binding response ciphertext input identity first second
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
  refine ⟨result, ?_, metadata⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 2 ⟨.Dh ⟨state, .Third⟩, word⟩
    ⟨.Dh ⟨next, .Fourth⟩, word⟩ before middle result
    (by intro pending impossible; cases impossible) step tail

/-- The actual second DH uses its saved identity and continues from its own journal/H state to the same original candidate completion. -/
theorem control_beacon_second_metadata_drive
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
    (first : absBytes state.dh1.bytes ≠ Pqxdh.zero32) :
    let cfg := controlRuntime initial prepared
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 4
        ⟨.Dh ⟨state, .Second⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .Second state) control binding response ciphertext word result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let next : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh2 := ⟨dhWord owner.identitySeed response.ephemeral_key⟩}
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.dh ⟨.LocalIdentity, response.ephemeral_key⟩)}), before.2)
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Second⟩ : agreement.DhPending).request =
      .ok ⟨.LocalIdentity, response.ephemeral_key⟩ := by
    simp only [agreement.DhPending.request, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input]
  have callback := control_beacon_dh_word_step initial prepared index exposed owner oneTime world stop state word
    .Second ⟨.LocalIdentity, response.ephemeral_key⟩ getter before
  have step : (.ok ⟨.Dh ⟨next, .Third⟩, word⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Dh ⟨state, .Second⟩, word⟩ before) := by
    rw [callback]
    change ((.ok ⟨.Dh ⟨next, .Third⟩, word⟩, middle) : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState) ∈
      support (pure (.ok ⟨.Dh ⟨next, .Third⟩, word⟩, middle) : ProbComp (RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState))
    simp only [support_pure, Set.mem_singleton_iff]
  obtain ⟨result, tail, metadata⟩ := control_beacon_third_metadata_drive initial prepared index exposed owner oneTime world stop
    next word middle control binding response ciphertext input identity first
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
  refine ⟨result, ?_, metadata⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 3 ⟨.Dh ⟨state, .Second⟩, word⟩
    ⟨.Dh ⟨next, .Third⟩, word⟩ before middle result
    (by intro pending impossible; cases impossible) step tail

/-- The actual first DH uses its saved prekey and actual converted Server identity and continues from its own journal/H state to the same original candidate completion. -/
theorem control_beacon_first_metadata_drive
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
    (identity : response.identity_key = control.expected_server_binding.identity_public_key) :
    let cfg := controlRuntime initial prepared
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 5
        ⟨.Dh ⟨state, .First⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .First state) control binding response ciphertext word result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let next : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh1 := ⟨dhWord owner.prekeyScalar state.remote_identity⟩}
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.dh ⟨.BeaconPrekey, state.remote_identity⟩)}), before.2)
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .First⟩ : agreement.DhPending).request =
      .ok ⟨.BeaconPrekey, state.remote_identity⟩ := by
    simp only [agreement.DhPending.request, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input]
  have callback := control_beacon_dh_word_step initial prepared index exposed owner oneTime world stop state word
    .First ⟨.BeaconPrekey, state.remote_identity⟩ getter before
  have step : (.ok ⟨.Dh ⟨next, .Second⟩, word⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Dh ⟨state, .First⟩, word⟩ before) := by
    rw [callback]
    change ((.ok ⟨.Dh ⟨next, .Second⟩, word⟩, middle) : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState) ∈
      support (pure (.ok ⟨.Dh ⟨next, .Second⟩, word⟩, middle) : ProbComp (RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState))
    simp only [support_pure, Set.mem_singleton_iff]
  obtain ⟨result, tail, metadata⟩ := control_beacon_second_metadata_drive initial prepared index exposed owner oneTime world stop
    next word middle control binding response ciphertext input identity
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
  refine ⟨result, ?_, metadata⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 4 ⟨.Dh ⟨state, .First⟩, word⟩
    ⟨.Dh ⟨next, .Second⟩, word⟩ before middle result
    (by intro pending impossible; cases impossible) step tail

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconTailState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconTailState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BeaconCandidateResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.BeaconCandidateResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_fourth_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_fourth_metadata_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_third_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_third_metadata_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_second_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_second_metadata_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_first_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_first_metadata_drive
