-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildComplete
/-! The actual root completion retains the admitted pending Server binding through literal suffix erasure and the same bounded driver. This strengthens local returned data without changing callbacks, root selection, observations, reached state or the registration computation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The admitted actual Server terminal program completes with its exact binding and symbolic reference, for every supported root handle. -/
theorem root_server_binding_completed (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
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
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server candidate binding⟩ word ∧ ready.agreement.pending.server_binding = candidate.server_binding := by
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

/-- The original actual Server root driver completes after its journal mask without any root-value or state-purity condition. -/
theorem server_root_binding_completed (candidate : pqxdh.PendingServerRegistration) (binding : session.RegistrationBinding)
    (word : Word) (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion ×
      (List (Option Handle) × StateH n source P KemSK))
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩))
    (supported : result ∈ support ((simulateQ driver
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program
          ⟨.Server candidate binding⟩ word))).run before)) :
    ∃ ready, result.1 = .server ready ∧ ready.agreement.binding = binding ∧
      ready.reference = RegistrationNativePlatformPublicAdapterArchivalRootReference.key
        ⟨.Server candidate binding⟩ word ∧ ready.agreement.pending.server_binding = candidate.server_binding := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_root_program_run cfg.setup cfg.checks
    cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index
    ⟨.Server candidate binding⟩ word before] at supported
  exact root_server_binding_completed cfg.setup.hmac index candidate binding word _ result admitted supported


/-- Every positive-fuel actual Server root branch completes with its original word and binding after the literal private suffix substitution. -/
theorem server_drive_root_binding_completed (fuel : Nat) (candidate : pqxdh.PendingServerRegistration)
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
      ready.agreement.pending.server_binding = candidate.server_binding := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
    simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  obtain ⟨ready, completed, bound, _reference, pendingBound⟩ := server_root_binding_completed cfg exposed index
    {candidate with root_key_input := ⟨RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace
      candidate.root_key_input.bytes RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
    binding word before actual
    (suffix_pending_admitted ⟨.Server candidate binding⟩
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero admitted) member
  exact ⟨ready, congrArg (fun completion => RustM.ok
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome.completed word completion)) completed, bound, pendingBound⟩

end Runtime

section Control
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

private theorem pending_replace_first {A S : Type} (work : ProbComp (A × S)) (actual : A × S)
    (member : actual ∈ support work) (value : A) (same : actual.1 = value) :
    (value, actual.2) ∈ support work := by
  have pairs : actual = (value, actual.2) := Prod.ext same rfl
  exact pairs ▸ member

/-- The actual last DH callback and original one-fuel root branch form a supported two-fuel Server completion. -/
theorem control_fourth_pending_drive {n : Nat}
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
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, .Fourth⟩, word⟩ before)
  obtain ⟨candidate, phase, admitted, candidateBound, _aux, _obs⟩ := control_fourth_step initial prepared exposed index
    world stop state word server registration binding input first second third scalar before stored actual member
  have step := pending_replace_first _ actual member _ phase
  obtain ⟨result, rootMember⟩ := OracleComp.support_nonempty
    (wordDriveRun cfg exposed index world stop 1 ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩ actual.2)
  obtain ⟨ready, complete, bound, pending⟩ := server_drive_root_binding_completed cfg exposed index 0 candidate binding word actual.2
    result admitted (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ rootMember)
  have root := pending_replace_first _ result rootMember _ complete
  refine ⟨ready, result.2, ?_, bound, pending.trans candidateBound⟩
  exact word_drive_extend cfg exposed index world stop 1 ⟨.Dh ⟨state, .Fourth⟩, word⟩
    ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩ before actual.2 _ (by intro pending impossible; cases impossible) step root

/-- The actual third DH callback preserves the earlier contributions and composes the original remaining two-fuel suffix. -/
theorem control_third_pending_drive {n : Nat}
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
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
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
  obtain ⟨ready, after, tail, bound, pending⟩ := control_fourth_pending_drive initial prepared exposed index world stop nextState word
    server registration binding input first second
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
    scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg exposed index world stop 2 ⟨.Dh ⟨state, .Third⟩, word⟩
    ⟨.Dh ⟨nextState, .Fourth⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (pending_replace_first _ actual member _ phase) tail


/-- The actual second DH callback retains the first contribution and composes the original remaining three-fuel suffix. -/
theorem control_second_pending_drive {n : Nat}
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
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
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
  obtain ⟨ready, after, tail, bound, pending⟩ := control_third_pending_drive initial prepared exposed index world stop nextState word
    server registration binding input first
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
    scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg exposed index world stop 3 ⟨.Dh ⟨state, .Second⟩, word⟩
    ⟨.Dh ⟨nextState, .Third⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (pending_replace_first _ actual member _ phase) tail


/-- The actual first DH callback supplies the first nonzero contribution internally and composes the full original five-fuel DH/root suffix. -/
theorem control_first_pending_drive {n : Nat}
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
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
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
  obtain ⟨ready, after, tail, bound, pending⟩ := control_second_pending_drive initial prepared exposed index world stop nextState word
    server registration binding input
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
    scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg exposed index world stop 4 ⟨.Dh ⟨state, .First⟩, word⟩
    ⟨.Dh ⟨nextState, .Second⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (pending_replace_first _ actual member _ phase) tail

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_server_binding_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_server_binding_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_binding_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_root_binding_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_drive_root_binding_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_drive_root_binding_completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_third_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_third_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_second_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_second_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_pending_drive
