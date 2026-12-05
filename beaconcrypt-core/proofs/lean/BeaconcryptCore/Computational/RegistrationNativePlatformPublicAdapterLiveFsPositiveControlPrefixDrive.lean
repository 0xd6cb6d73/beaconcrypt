-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlDhDrive
/-! The original configured Server driver composes generation, encapsulation and both conversions with its actual four-DH and root suffix. Every continuation starts from the preceding callback’s complete reached state; no whole-prefix success, source equation or state reset is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

private theorem replace_first {A S : Type} (work : ProbComp (A × S)) (actual : A × S)
    (member : actual ∈ support work) (value : A) (same : actual.1 = value) :
    (value, actual.2) ∈ support work := by
  have pairs : actual = (value, actual.2) := Prod.ext same rfl
  exact pairs ▸ member

/-- Actual identity conversion and its own reached auxiliary compose the original five-fuel DH/root suffix. -/
theorem control_secret_drive {n : Nat}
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
        (wordDriveRun cfg exposed index world stop 6 ⟨.ConvertSecret ⟨state⟩, word⟩ before) ∧
      ready.agreement.binding = binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.ConvertSecret ⟨state⟩, word⟩ before)
  have facts := control_secret_step initial prepared exposed index world stop state word server .Fresh registration binding
    input before actual member
  let nextState := RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  obtain ⟨ready, after, tail, bound⟩ := control_first_drive initial prepared exposed index world stop nextState word
    server registration binding input scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound⟩
  exact word_drive_extend cfg exposed index world stop 5 ⟨.ConvertSecret ⟨state⟩, word⟩
    ⟨.Dh ⟨nextState, .First⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (replace_first _ actual member _ facts.1) tail

/-- Actual authenticated public conversion composes the remaining six-fuel suffix from its complete reached state. -/
theorem control_public_drive {n : Nat}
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
        (wordDriveRun cfg exposed index world stop 7 ⟨.ConvertPublic ⟨state⟩, word⟩ before) ∧
      ready.agreement.binding = binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.ConvertPublic ⟨state⟩, word⟩ before)
  have facts := control_public_step initial prepared exposed index world stop state word server .Fresh registration binding
    input before actual member
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := registration.beacon_identity_public_key}
  obtain ⟨ready, after, tail, bound⟩ := control_secret_drive initial prepared exposed index world stop nextState word
    server registration binding input scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound⟩
  exact word_drive_extend cfg exposed index world stop 6 ⟨.ConvertPublic ⟨state⟩, word⟩
    ⟨.ConvertSecret ⟨nextState⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (replace_first _ actual member _ facts.1) tail

/-- Actual encapsulation keeps its genuine symbolic Word through the remaining seven-fuel Server suffix. -/
theorem control_encapsulate_drive {n : Nat}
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
    ∃ shared ready after, (.ok (.completed shared (.server ready)), after) ∈ support
        (wordDriveRun cfg exposed index world stop 8 ⟨.Encapsulate ⟨state⟩, word⟩ before) ∧
      ready.agreement.binding = binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.Encapsulate ⟨state⟩, word⟩ before)
  obtain ⟨ciphertext, shared, phase, auxiliary, _observations⟩ := control_encapsulate_step initial prepared exposed index
    world stop state word server .Fresh registration binding input before actual member
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
    kem_ciphertext := ciphertext, kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
  obtain ⟨ready, after, tail, bound⟩ := control_public_drive initial prepared exposed index world stop nextState shared
    server registration binding input scalar actual.2 (auxiliary.trans stored)
  refine ⟨shared, ready, after, ?_, bound⟩
  exact word_drive_extend cfg exposed index world stop 7 ⟨.Encapsulate ⟨state⟩, word⟩
    ⟨.ConvertPublic ⟨nextState⟩, shared⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (replace_first _ actual member _ phase) tail

/-- The original actual nine-fuel configured fresh Server driver has a supported Server completion and derives all callback success and nonzero DH conditions internally. -/
theorem control_server_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (before : List (Option Handle) × StateH n control Unit Unit)
 :
    let cfg := controlRuntime initial prepared
    ∃ shared ready after, (.ok (.completed shared (.server ready)), after) ∈ support
        (wordDriveRun cfg exposed index world stop 9 ⟨.GenerateEphemeral ⟨state⟩, word⟩ before) ∧
      ready.agreement.binding = binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.GenerateEphemeral ⟨state⟩, word⟩ before)
  obtain ⟨scalar, phase, stored, _observations⟩ := control_generate_step initial prepared exposed index world stop
    state word before actual member
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
    ephemeral_public_key := PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar)}
  obtain ⟨shared, ready, after, tail, bound⟩ := control_encapsulate_drive initial prepared exposed index world stop nextState word
    server registration binding input scalar actual.2 stored
  refine ⟨shared, ready, after, ?_, bound⟩
  exact word_drive_extend cfg exposed index world stop 8 ⟨.GenerateEphemeral ⟨state⟩, word⟩
    ⟨.Encapsulate ⟨nextState⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (replace_first _ actual member _ phase) tail

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_secret_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_secret_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_public_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_public_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_encapsulate_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_encapsulate_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_drive
