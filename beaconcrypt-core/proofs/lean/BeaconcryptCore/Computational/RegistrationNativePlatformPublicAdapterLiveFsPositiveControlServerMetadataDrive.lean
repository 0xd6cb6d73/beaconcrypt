-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlServerCandidateFields
/-! The unchanged bounded Server DH suffix retains the actual ciphertext, ephemeral key and ordered root input through completion. Local predicates name the same pre-clear candidate and actual reference as proved output data. -/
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
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource (dhWord)

/-- Remaining original Server DH callbacks update only their corresponding contributions and transient KEM slot. -/
noncomputable def serverTailState (seed scalar : PqxdhJointGapDh.ScalarBytes)
    (registration : pqxdh.VerifiedInitKex) (position : agreement.DhPosition)
    (state : agreement.AgreementState) : agreement.AgreementState :=
  let before := RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  let fourth := dhWord scalar registration.beacon_one_time_public_key
  match position with
  | .Fourth => {before with dh4 := ⟨fourth⟩}
  | .Third => {before with dh3 := ⟨dhWord scalar registration.beacon_prekey_public_key⟩, dh4 := ⟨fourth⟩}
  | .Second => {before with dh2 := ⟨dhWord scalar state.remote_identity⟩, dh3 := ⟨dhWord scalar registration.beacon_prekey_public_key⟩, dh4 := ⟨fourth⟩}
  | .First => {before with dh1 := ⟨dhWord seed registration.beacon_prekey_public_key⟩, dh2 := ⟨dhWord scalar state.remote_identity⟩, dh3 := ⟨dhWord scalar registration.beacon_prekey_public_key⟩, dh4 := ⟨fourth⟩}

/-- Exact original pre-clear candidate fields, including all ordered DH and KEM bytes. -/
def ServerCandidateMetadata (state : agreement.AgreementState) (binding : session.RegistrationBinding)
    (registration : pqxdh.VerifiedInitKex) (candidate : pqxdh.PendingServerRegistration) : Prop :=
  candidate.server_binding = binding.server_pin.binding ∧
  candidate.ephemeral_public_key = state.ephemeral_public_key ∧
  candidate.kem_ciphertext = state.kem_ciphertext ∧
  absBytes candidate.registration_id.bytes = (absVerified registration).rid ∧
  absBytes candidate.root_key_input.bytes = Pqxdh.pqxdhIKM
    (absBytes state.dh1.bytes) (absBytes state.dh2.bytes) (absBytes state.dh3.bytes)
    (absBytes state.dh4.bytes) (absBytes state.kem.bytes)

/-- The actual Ready keeps the same candidate metadata and exact original reference, clearing only root input. -/
def ServerCandidateResult (state : agreement.AgreementState) (binding : session.RegistrationBinding)
    (registration : pqxdh.VerifiedInitKex) (word : Word)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) : Prop :=
  ready.agreement.binding = binding ∧ ∃ candidate,
    ready.agreement.pending = {candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩} ∧
    ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
      ⟨.Server {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
        candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩} binding⟩ word ∧
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩) ∧
    ServerCandidateMetadata state binding registration candidate

private theorem metadata_replace_first {A S : Type} (work : ProbComp (A × S)) (actual : A × S)
    (member : actual ∈ support work) (value : A) (same : actual.1 = value) :
    (value, actual.2) ∈ support work := by
  have pairs : actual = (value, actual.2) := Prod.ext same rfl
  exact pairs ▸ member

/-- The actual fourth DH callback and original root suffix retain the same complete candidate metadata and reached state. -/
theorem control_fourth_metadata_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (first : PqxdhRefinement.absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : PqxdhRefinement.absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : PqxdhRefinement.absBytes state.dh3.bytes ≠ Pqxdh.zero32)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed word (.server ready)), after) ∈ support
        (wordDriveRun cfg exposed index world stop 2 ⟨.Dh ⟨state, .Fourth⟩, word⟩ before) ∧
      ServerCandidateResult (serverTailState initial.created.seed scalar registration .Fourth state)
        binding registration word ready := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, .Fourth⟩, word⟩ before)
  obtain ⟨candidate, phase, admitted, candidateBound, ciphertext, ephemeral, identifier, rootInput, _aux, _obs⟩ :=
    control_fourth_metadata_step initial prepared exposed index world stop state word server registration binding
      input first second third scalar before stored actual member
  have step := metadata_replace_first _ actual member _ phase
  obtain ⟨result, rootMember⟩ := OracleComp.support_nonempty
    (wordDriveRun cfg exposed index world stop 1 ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩ actual.2)
  obtain ⟨ready, complete, bound, pending, reference⟩ := server_drive_candidate_completed cfg exposed index
    0 candidate binding word actual.2 result admitted
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ rootMember)
  have root := metadata_replace_first _ result rootMember _ complete
  refine ⟨ready, result.2, ?_, bound, candidate, pending, reference, admitted,
    candidateBound, ephemeral, ciphertext, identifier, rootInput⟩
  exact word_drive_extend cfg exposed index world stop 1 ⟨.Dh ⟨state, .Fourth⟩, word⟩
    ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) step root

/-- The actual third DH callback preserves the earlier contributions and composes the original remaining two-fuel suffix. -/
theorem control_third_metadata_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (first : PqxdhRefinement.absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : PqxdhRefinement.absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed word (.server ready)), after) ∈ support
        (wordDriveRun cfg exposed index world stop 3 ⟨.Dh ⟨state, .Third⟩, word⟩ before) ∧
      ServerCandidateResult (serverTailState initial.created.seed scalar registration .Third state)
        binding registration word ready := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, .Third⟩, word⟩ before)
  have facts := control_dh_step initial prepared exposed index world stop state word server .Fresh registration binding
    input scalar .Third before stored actual member
  let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
    scalar registration.beacon_prekey_public_key
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh3 := ⟨reply⟩}
  have phase : actual.1 = .ok ⟨.Dh ⟨nextState, .Fourth⟩, word⟩ := by
    have resumed := facts.1
    change actual.1 = RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Third⟩ : agreement.DhPending).resume
      (.Some reply)) at resumed
    exact resumed.trans (by simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance, agreement.DhPending.resume,
      ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok]; rfl)
  obtain ⟨ready, after, tail, metadata⟩ := control_fourth_metadata_drive initial prepared exposed index world stop nextState word
    server registration binding input first second
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
    scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, metadata⟩
  exact word_drive_extend cfg exposed index world stop 2 ⟨.Dh ⟨state, .Third⟩, word⟩
    ⟨.Dh ⟨nextState, .Fourth⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (metadata_replace_first _ actual member _ phase) tail


/-- The actual second DH callback retains the first contribution and composes the original remaining three-fuel suffix. -/
theorem control_second_metadata_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (first : PqxdhRefinement.absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed word (.server ready)), after) ∈ support
        (wordDriveRun cfg exposed index world stop 4 ⟨.Dh ⟨state, .Second⟩, word⟩ before) ∧
      ServerCandidateResult (serverTailState initial.created.seed scalar registration .Second state)
        binding registration word ready := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, .Second⟩, word⟩ before)
  have facts := control_dh_step initial prepared exposed index world stop state word server .Fresh registration binding
    input scalar .Second before stored actual member
  let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
    scalar state.remote_identity
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh2 := ⟨reply⟩}
  have phase : actual.1 = .ok ⟨.Dh ⟨nextState, .Third⟩, word⟩ := by
    have resumed := facts.1
    change actual.1 = RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Second⟩ : agreement.DhPending).resume
      (.Some reply)) at resumed
    exact resumed.trans (by simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance, agreement.DhPending.resume,
      ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok]; rfl)
  obtain ⟨ready, after, tail, metadata⟩ := control_third_metadata_drive initial prepared exposed index world stop nextState word
    server registration binding input first
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
    scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, metadata⟩
  exact word_drive_extend cfg exposed index world stop 3 ⟨.Dh ⟨state, .Second⟩, word⟩
    ⟨.Dh ⟨nextState, .Third⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (metadata_replace_first _ actual member _ phase) tail



/-- The actual first DH callback supplies the first nonzero contribution internally and composes the full original five-fuel DH/root suffix. -/
theorem control_first_metadata_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed word (.server ready)), after) ∈ support
        (wordDriveRun cfg exposed index world stop 5 ⟨.Dh ⟨state, .First⟩, word⟩ before) ∧
      ServerCandidateResult (serverTailState initial.created.seed scalar registration .First state)
        binding registration word ready := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, .First⟩, word⟩ before)
  have facts := control_dh_step initial prepared exposed index world stop state word server .Fresh registration binding
    input scalar .First before stored actual member
  let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
    initial.created.seed registration.beacon_prekey_public_key
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh1 := ⟨reply⟩}
  have phase : actual.1 = .ok ⟨.Dh ⟨nextState, .Second⟩, word⟩ := by
    have resumed := facts.1
    change actual.1 = RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .First⟩ : agreement.DhPending).resume
      (.Some reply)) at resumed
    exact resumed.trans (by simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance, agreement.DhPending.resume,
      ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok]; rfl)
  obtain ⟨ready, after, tail, metadata⟩ := control_second_metadata_drive initial prepared exposed index world stop nextState word
    server registration binding input
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
    scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, metadata⟩
  exact word_drive_extend cfg exposed index world stop 4 ⟨.Dh ⟨state, .First⟩, word⟩
    ⟨.Dh ⟨nextState, .Second⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (metadata_replace_first _ actual member _ phase) tail

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.serverTailState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.serverTailState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ServerCandidateMetadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ServerCandidateMetadata
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ServerCandidateResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ServerCandidateResult
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_metadata_drive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_third_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_third_metadata_drive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_second_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_second_metadata_drive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_metadata_drive
