-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconDhDrive
/-! The literal actual Beacon prefix composes public/secret conversion and selected-row decapsulation with its original bounded DH/root tail. Completed outcomes retain their exact reached state when the original fuel includes an unused iteration after intercepted root completion. -/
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
section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- A completed actual root-driver outcome and its exact reached state remain supported at the next fuel, since root interception already terminates that run. -/
theorem beacon_completed_fuel_succ (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (word : Word) (completion : RegistrationNativePlatformPublicAdapterArchivalRootReference.Completion)
    (before after : BState)
    (supported : (.ok (.completed word completion), after) ∈ support
      (beaconWordDriveRun cfg index exposed owner oneTime world stop fuel frame before)) :
    (.ok (.completed word completion), after) ∈ support
      (beaconWordDriveRun cfg index exposed owner oneTime world stop (fuel + 1) frame before) := by
  classical
  induction fuel generalizing frame before after with
  | zero =>
    simp only [beaconWordDriveRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive,
      simulateQ_pure, StateT.run_pure] at supported
    have same := OracleComp.eq_of_mem_support_pure _ supported
    cases same
  | succ fuel ih =>
    by_cases rooted : ∃ pending, frame.skeleton = .RootKdf pending
    · obtain ⟨pending, phase⟩ := rooted
      simpa only [beaconWordDriveRun, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase] using supported
    · have nonroot : ∀ pending, frame.skeleton ≠ .RootKdf pending := by
        intro pending equality
        exact rooted ⟨pending, equality⟩
      rw [beacon_word_drive_nonroot_run cfg index exposed owner oneTime world stop fuel frame before nonroot] at supported
      rw [beacon_word_drive_nonroot_run cfg index exposed owner oneTime world stop (fuel + 1) frame before nonroot,
        mem_support_bind_iff]
      obtain ⟨⟨reply, middle⟩, step, tail⟩ := OracleComp.mem_support_bind_peel _ _ supported
      cases reply with
      | ok next => exact ⟨(.ok next, middle), step, ih next middle after tail⟩
      | fail error =>
        have same := OracleComp.eq_of_mem_support_pure _ tail
        cases same
      | div =>
        have same := OracleComp.eq_of_mem_support_pure _ tail
        cases same

end Generic

section Control
variable {n : Nat}
local notation "source" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] agreement.finish_dh
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source Unit Unit)

/-- Actual selected-row decapsulation and the original four-DH/root tail retain one joint complete supported result and its exact pre-clear metadata. -/
theorem control_beacon_decap_metadata_drive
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
    (challenge : response.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray (controlRuntime initial prepared).challenge)
    (handle : owner.kemHandle = (controlRuntime initial prepared).selected)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (found : before.2.2.1.2.1.1.keys[(controlRuntime initial prepared).selected]? = some pair) :
    let cfg := controlRuntime initial prepared
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 6
        ⟨.Decapsulate ⟨state⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .First state) control binding response ciphertext Word.atom result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let next := RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  let provider := (RegistrationNativeSecretWordKemPool.record (.decapsulate cfg.selected cfg.challenge)
    (some Word.atom) before.2.2.1.2.1.1, before.2.2.1.2.1.2)
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray cfg.challenge)))}),
    (before.2.1, ((before.2.2.1.1, (provider, before.2.2.1.2.2)), before.2.2.2)))
  have getter : (⟨next⟩ : agreement.DecapsulationPending).ciphertext =
      .ok (.Some (PqxdhAcceptedRegistration.ciphertextArray cfg.challenge)) := by
    simp only [agreement.DecapsulationPending.ciphertext, next, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input, challenge]
    rfl
  have callback := control_beacon_decap_word_step initial prepared index exposed owner oneTime world stop state word before handle pair found getter
  have step : (.ok ⟨.Dh ⟨next, .First⟩, Word.atom⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Decapsulate ⟨state⟩, word⟩ before) := by
    rw [callback]
    change ((.ok ⟨.Dh ⟨next, .First⟩, Word.atom⟩, middle) : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState) ∈
      support (pure (.ok ⟨.Dh ⟨next, .First⟩, Word.atom⟩, middle) : ProbComp (RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState))
    simp only [support_pure, Set.mem_singleton_iff]
  obtain ⟨result, tail, metadata⟩ := control_beacon_first_metadata_drive initial prepared index exposed owner oneTime world stop
    next Word.atom middle control binding response ciphertext input identity
  refine ⟨result, ?_, metadata⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 5 ⟨.Decapsulate ⟨state⟩, word⟩
    ⟨.Dh ⟨next, .First⟩, Word.atom⟩ before middle result
    (by intro pending impossible; cases impossible) step tail

/-- Actual saved-identity conversion continues through selected decapsulation and all original DH/root callbacks from the same reached state. -/
theorem control_beacon_secret_metadata_drive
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
    (challenge : response.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray (controlRuntime initial prepared).challenge)
    (handle : owner.kemHandle = (controlRuntime initial prepared).selected)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (found : before.2.2.1.2.1.1.keys[(controlRuntime initial prepared).selected]? = some pair) :
    let cfg := controlRuntime initial prepared
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 7
        ⟨.ConvertSecret ⟨state⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .First state) control binding response ciphertext Word.atom result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let next := RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.convertSecret .LocalIdentity)}), before.2)
  have callback := control_beacon_secret_word_step initial prepared index exposed owner oneTime world stop state word before
  have step : (.ok ⟨.Decapsulate ⟨next⟩, word⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.ConvertSecret ⟨state⟩, word⟩ before) := by
    rw [callback]
    simp only [agreement.SecretConversionPending.resume, next, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance, ite_true, RawCtxMaterialInterpretation.rust_map_ok, support_pure, Set.mem_singleton_iff, middle]
  obtain ⟨result, tail, metadata⟩ := control_beacon_decap_metadata_drive initial prepared index exposed owner oneTime world stop
    next word middle control binding response ciphertext input identity challenge handle pair found
  refine ⟨result, ?_, metadata⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 6 ⟨.ConvertSecret ⟨state⟩, word⟩
    ⟨.Decapsulate ⟨next⟩, word⟩ before middle result
    (by intro pending impossible; cases impossible) step tail

/-- Actual public conversion retains the converted Server identity through the original selected decapsulation, four ordered DH callbacks and root completion. -/
theorem control_beacon_public_metadata_drive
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
    (challenge : response.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray (controlRuntime initial prepared).challenge)
    (handle : owner.kemHandle = (controlRuntime initial prepared).selected)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (found : before.2.2.1.2.1.1.keys[(controlRuntime initial prepared).selected]? = some pair) :
    let cfg := controlRuntime initial prepared
    ∃ result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState,
      result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 8
        ⟨.ConvertPublic ⟨state⟩, word⟩ before) ∧
      BeaconCandidateResult (beaconTailState owner oneTime response .First
        {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := response.identity_key}) control binding response ciphertext Word.atom result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  let next : agreement.AgreementState :=
    {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := response.identity_key}
  let middle : BState := ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.convertPublic response.identity_key)}), before.2)
  have getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).public_key = .ok response.identity_key := by
    simp only [agreement.PublicConversionPending.public_key, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input]
  have callback := control_beacon_public_word_step initial prepared index exposed owner oneTime world stop state word
    response.identity_key getter before
  have step : (.ok ⟨.ConvertSecret ⟨next⟩, word⟩, middle) ∈ support
      (beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.ConvertPublic ⟨state⟩, word⟩ before) := by
    rw [callback]
    change ((.ok ⟨.ConvertSecret ⟨next⟩, word⟩, middle) : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState) ∈
      support (pure (.ok ⟨.ConvertSecret ⟨next⟩, word⟩, middle) : ProbComp (RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × BState))
    simp only [support_pure, Set.mem_singleton_iff]
  obtain ⟨result, tail, metadata⟩ := control_beacon_secret_metadata_drive initial prepared index exposed owner oneTime world stop
    next word middle control binding response ciphertext input identity challenge handle pair found
  refine ⟨result, ?_, metadata⟩
  exact beacon_word_drive_extend cfg index exposed owner oneTime world stop 7 ⟨.ConvertPublic ⟨state⟩, word⟩
    ⟨.ConvertSecret ⟨next⟩, word⟩ before middle result
    (by intro pending impossible; cases impossible) step tail

/-- The literal original nine-fuel Beacon entry retains its own constructed running state and same actual supported completion, retaining local identity, row and challenge facts for concrete physical-prefix discharge. -/
theorem control_beacon_entry_metadata_supported
    (initial : RegistrationNativeExperiment.Initial n Unit source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (authenticated : registration.AuthenticatedResponse) (before : BState)
    (coherent : authenticated.control.expected_server_binding = authenticated.binding.server_pin.binding)
    (identity : authenticated.packet.public.identity_key = authenticated.control.expected_server_binding.identity_public_key)
    (challenge : authenticated.packet.public.kem_cipher_text = PqxdhAcceptedRegistration.ciphertextArray (controlRuntime initial prepared).challenge)
    (handle : owner.kemHandle = (controlRuntime initial prepared).selected)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (found : before.2.2.1.2.1.1.keys[(controlRuntime initial prepared).selected]? = some pair) :
    let cfg := controlRuntime initial prepared
    ∃ (state : agreement.AgreementState)
      (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState),
      agreement.AgreementState.new (.Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application) = .ok state ∧
      state.input = .Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application ∧
      result ∈ support (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)).run before)) ∧
      BeaconCandidateResult (beaconTailState owner oneTime authenticated.packet.public .First
        {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with remote_identity := authenticated.packet.public.identity_key})
        authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application Word.atom result.1 := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨state, created, retained⟩ := original_agreement_state
    (.Beacon authenticated.control authenticated.binding authenticated.packet.public authenticated.packet.application)
  have admitted := KeyAgreement.beacon_entry_refines authenticated coherent
  rw [created, Aeneas.Std.bind_tc_ok] at admitted
  have entry : RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 9
        ⟨.ConvertPublic ⟨state⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ := by
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon, admitted,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission]
  obtain ⟨result, member, metadata⟩ := control_beacon_public_metadata_drive initial prepared index exposed owner oneTime world stop
    state RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before authenticated.control authenticated.binding
    authenticated.packet.public authenticated.packet.application retained identity challenge handle pair found
  obtain ⟨candidate, complete, admittedRoot, bound, assigned, rootInput⟩ := metadata
  have same : result = (.ok (.completed Word.atom (.beacon
      ⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, authenticated.binding, authenticated.packet.application,
        RegistrationNativePlatformPublicAdapterArchivalRootReference.key
          (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending
            ⟨.Beacon candidate authenticated.binding authenticated.packet.application⟩ RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero) Word.atom⟩)), result.2) := Prod.ext complete rfl
  rw [same] at member
  have longer := beacon_completed_fuel_succ cfg index exposed owner oneTime world stop 8
    ⟨.ConvertPublic ⟨state⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ Word.atom _ before result.2 member
  refine ⟨state, result, created, retained, ?_, candidate, complete, admittedRoot, bound, assigned, rootInput⟩
  rw [entry]
  change result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop 9
    ⟨.ConvertPublic ⟨state⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ before)
  rw [same]
  exact longer

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_completed_fuel_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_completed_fuel_succ

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_decap_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_decap_metadata_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_secret_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_secret_metadata_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_public_metadata_drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_public_metadata_drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_entry_metadata_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_entry_metadata_supported
