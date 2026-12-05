-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSelectedGetter
/-! The same actual Generate and matching encapsulation callbacks feed the original bounded Server driver. Exact atom selection is tied to the genuine provider phase and authenticated key at the reached state; no separate execution or whole-driver success is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

private theorem selected_generate_source (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.GenerateEphemeral ⟨state⟩, word⟩ =
      (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
          RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EphemeralPending).resume reply)) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.generate .ServerEphemeral, word) :
          OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.generate .ServerEphemeral, word))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, agreement.EphemeralPending.role,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, bind_pure_comp]
  rfl

/-- The actual original generation step preserves the complete private provider at its own full observation/H poststate. -/
theorem word_generate_provider_view {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support (wordStepRun cfg exposed index world stop
      ⟨.GenerateEphemeral ⟨state⟩, word⟩ before)) :
    providerView result.2.2 = providerView before.2 := by
  dsimp only [wordStepRun] at supported
  rw [selected_generate_source] at supported
  obtain ⟨actual, member, rfl⟩ := mapped_old_support cfg exposed index world stop _ _ before result supported
  have frame := server_generate_provider_view cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge exposed _ .ServerEphemeral word before.2 actual member
  exact frame

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Matching the actual authenticated key and fresh reached provider makes the original encapsulation step carry the atom and its exact challenge. -/
theorem control_matching_encapsulate_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server status registration binding)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (matching : RegistrationRootInput.pqKey registration.beacon_pq_public_key = (controlRuntime initial prepared).publicKey)
    (fresh : before.2.1.2.1.2 = none)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame ×
      (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (wordStepRun cfg true index world stop ⟨.Encapsulate ⟨state⟩, word⟩ before) →
    result.1 = .ok ⟨.ConvertPublic ⟨{RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
          kem_ciphertext := PqxdhAcceptedRegistration.ciphertextArray cfg.challenge,
          kem := ⟨RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩}⟩,
      RegistrationNativeSecretWord.Word.atom⟩ ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧
      result.2.1 = before.1 := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EncapsulationPending).public_key =
      .ok (.Some registration.beacon_pq_public_key) := by
    have actual := (KeyAgreement.conversion_kem_requests_refine
      (RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)).2.1
    simpa only [RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input] using actual
  dsimp only [wordStepRun] at supported
  rw [word_encapsulate_step state word _ getter] at supported
  obtain ⟨actual, member, same⟩ := mapped_old_support cfg true index world stop _ _ before result supported
  have facts := server_matching_getter_supported cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge _ registration.beacon_pq_public_key word before.2 actual rfl matching fresh member
  subst result
  refine ⟨?_, facts.2.2, rfl⟩
  rw [facts.1]
  rfl

private theorem selected_replace_first {A S : Type} (work : ProbComp (A × S)) (actual : A × S)
    (member : actual ∈ support work) (value : A) (same : actual.1 = value) :
    (value, actual.2) ∈ support work := by
  have pairs : actual = (value, actual.2) := Prod.ext same rfl
  exact pairs ▸ member

/-- The original eight-fuel matching encapsulation suffix reaches an actual Server completion with the same selected atom. -/
theorem control_matching_encapsulate_drive {n : Nat}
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
      ready.agreement.binding = binding := by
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
  obtain ⟨ready, after, tail, bound⟩ := control_public_drive initial prepared true index world stop nextState
    RegistrationNativeSecretWord.Word.atom server registration binding input scalar actual.2 (auxiliary.trans stored)
  refine ⟨ready, after, ?_, bound⟩
  exact word_drive_extend cfg true index world stop 7 ⟨.Encapsulate ⟨state⟩, word⟩
    ⟨.ConvertPublic ⟨nextState⟩, RegistrationNativeSecretWord.Word.atom⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (selected_replace_first _ actual member _ phase) tail

/-- The original nine-fuel Server driver selects the same atom from its actual fresh provider and authenticated matching key. -/
theorem control_matching_server_drive {n : Nat}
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
      ready.agreement.binding = binding := by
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
  obtain ⟨ready, after, tail, bound⟩ := control_matching_encapsulate_drive initial prepared index world stop nextState
    word server registration binding input scalar actual.2 stored matching actualFresh
  refine ⟨ready, after, ?_, bound⟩
  exact word_drive_extend cfg true index world stop 8 ⟨.GenerateEphemeral ⟨state⟩, word⟩
    ⟨.Encapsulate ⟨nextState⟩, word⟩ before actual.2 _
    (by intro pending impossible; cases impossible) (selected_replace_first _ actual member _ phase) tail

/-- Actual fresh Server entry uses the same authenticated matching key and reached provider to complete with the selected atom. -/
theorem control_matching_entry_supported {n : Nat}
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
      ready.agreement.binding = authenticated.binding := by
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
  obtain ⟨ready, after, member, bound⟩ := control_matching_server_drive initial prepared index world stop state
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial server authenticated.registration
    authenticated.binding retained before matching fresh
  refine ⟨ready, after, ?_, bound⟩
  rw [entry]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_generate_provider_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.word_generate_provider_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_encapsulate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_encapsulate_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_encapsulate_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_encapsulate_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_server_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_server_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_entry_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_matching_entry_supported
