-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPendingDriver
/-! The same actual selected Server entry retains its pending binding through original conversion, Generate and encapsulation callbacks. Supported continuations keep the original bounded computation, selected atom and complete reached states; no new execution or caller binding certificate is supplied. -/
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

private theorem entry_replace_first {A S : Type} (work : ProbComp (A × S)) (actual : A × S)
    (member : actual ∈ support work) (value : A) (same : actual.1 = value) :
    (value, actual.2) ∈ support work := by
  have pairs : actual = (value, actual.2) := Prod.ext same rfl
  exact pairs ▸ member

/-- Actual identity conversion and its own reached auxiliary compose the original five-fuel DH/root suffix. -/
theorem control_secret_pending_drive {n : Nat}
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
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.ConvertSecret ⟨state⟩, word⟩ before)
  have facts := control_secret_step initial prepared exposed index world stop state word server .Fresh registration binding
    input before actual member
  let nextState := RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  obtain ⟨ready, after, tail, bound, pending⟩ := control_first_pending_drive initial prepared exposed index world stop nextState word
    server registration binding input scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg exposed index world stop 5 ⟨.ConvertSecret ⟨state⟩, word⟩
    ⟨.Dh ⟨nextState, .First⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (entry_replace_first _ actual member _ facts.1) tail


/-- Actual authenticated public conversion composes the remaining six-fuel suffix from its complete reached state. -/
theorem control_public_pending_drive {n : Nat}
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
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg exposed index world stop ⟨.ConvertPublic ⟨state⟩, word⟩ before)
  have facts := control_public_step initial prepared exposed index world stop state word server .Fresh registration binding
    input before actual member
  let nextState : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := registration.beacon_identity_public_key}
  obtain ⟨ready, after, tail, bound, pending⟩ := control_secret_pending_drive initial prepared exposed index world stop nextState word
    server registration binding input scalar actual.2 (facts.2.1.trans stored)
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg exposed index world stop 6 ⟨.ConvertPublic ⟨state⟩, word⟩
    ⟨.ConvertSecret ⟨nextState⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (entry_replace_first _ actual member _ facts.1) tail


/-- The original eight-fuel matching encapsulation suffix reaches an actual Server completion with the same selected atom. -/
theorem control_matching_encapsulate_pending_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩)
    (matching : RegistrationRootInput.pqKey registration.beacon_pq_public_key = (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), after) ∈ support
        (wordDriveRun cfg true index world stop 8 ⟨.Encapsulate ⟨state⟩, word⟩ before) ∧
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg true index world stop ⟨.Encapsulate ⟨state⟩, word⟩ before)
  obtain ⟨phase, auxiliary, _observations⟩ := control_matching_encapsulate_step initial prepared index world stop
    state word server .Fresh registration binding input before matching fresh actual member
  let nextState : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
        kem_ciphertext := PqxdhAcceptedRegistration.ciphertextArray cfg.challenge,
        kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}
  obtain ⟨ready, after, tail, bound, pending⟩ := control_public_pending_drive initial prepared true index world stop nextState
    RegistrationNativeSecretWord.Word.atom server registration binding input scalar actual.2 (auxiliary.trans stored)
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg true index world stop 7 ⟨.Encapsulate ⟨state⟩, word⟩
    ⟨.ConvertPublic ⟨nextState⟩, RegistrationNativeSecretWord.Word.atom⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (entry_replace_first _ actual member _ phase) tail


/-- The original nine-fuel Server driver selects the same atom from its actual fresh provider and authenticated matching key. -/
theorem control_matching_server_pending_drive {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (matching : RegistrationRootInput.pqKey registration.beacon_pq_public_key = (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), after) ∈ support
        (wordDriveRun cfg true index world stop 9 ⟨.GenerateEphemeral ⟨state⟩, word⟩ before) ∧
      ready.agreement.binding = binding ∧ ready.agreement.pending.server_binding = binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨actual, member⟩ := OracleComp.support_nonempty
    (wordStepRun cfg true index world stop ⟨.GenerateEphemeral ⟨state⟩, word⟩ before)
  obtain ⟨scalar, phase, stored, _observations⟩ := control_generate_step initial prepared true index world stop
    state word before actual member
  have provider := word_generate_provider_view cfg true index world stop state word before actual member
  have actualFresh : actual.2.2.1.2.1.2 = none := (congrArg Prod.snd provider).trans fresh
  let nextState : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
        ephemeral_public_key := PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar)}
  obtain ⟨ready, after, tail, bound, pending⟩ := control_matching_encapsulate_pending_drive initial prepared index world stop nextState
    word server registration binding input scalar actual.2 stored matching actualFresh
  refine ⟨ready, after, ?_, bound, pending⟩
  exact word_drive_extend cfg true index world stop 8 ⟨.GenerateEphemeral ⟨state⟩, word⟩
    ⟨.Encapsulate ⟨nextState⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (entry_replace_first _ actual member _ phase) tail


/-- Actual fresh Server entry uses the same authenticated matching key and reached provider to complete with the selected atom. -/
theorem control_matching_entry_pending_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (matching : RegistrationRootInput.pqKey authenticated.registration.beacon_pq_public_key =
      (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (.completed RegistrationNativeSecretWord.Word.atom (.server ready)), after) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge true index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated)).run before)) ∧
      ready.agreement.binding = authenticated.binding ∧
      ready.agreement.pending.server_binding = authenticated.binding.server_pin.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨state, created, retained⟩ := original_agreement_state
    (.Server server .Fresh authenticated.registration authenticated.binding)
  have admitted := (KeyAgreement.server_entry_refines server authenticated).2
  rw [created, Aeneas.Std.bind_tc_ok] at admitted
  have entry : RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 9
        ⟨.GenerateEphemeral ⟨state⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ := by
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server, admitted,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission]
  obtain ⟨ready, after, member, bound, pending⟩ := control_matching_server_pending_drive initial prepared index world stop state
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial server authenticated.registration
    authenticated.binding retained before matching fresh
  refine ⟨ready, after, ?_, bound, pending⟩
  rw [entry]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_secret_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_secret_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_public_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_public_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_encapsulate_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_encapsulate_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_server_pending_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_server_pending_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_entry_pending_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_entry_pending_supported
