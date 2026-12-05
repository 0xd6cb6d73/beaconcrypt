-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlDhSymmetry
/-! The actual Beacon Word phases keep their saved owner, local request journal, observations and complete reached H state. Exact local step equations retain the original phase resumes and the original bounded driver. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleInstall (beaconDriverFlatH beacon_flat_h_run)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
local notation "BState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)

/-- The actual complete Beacon non-root Word step uses the same saved owner and full local/observed H state. -/
noncomputable def beaconWordStepRun (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : BState) :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame))).run before)

/-- The actual bounded Beacon driver starts at the same complete owner/journal/observed state. -/
noncomputable def beaconWordDriveRun (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : BState) :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    ((simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame)).run before)

/-- Flattening the actual old query changes only the association of its complete local result. -/
theorem beacon_old_flat_query_run (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) (before : BState) :
    (simulateQ (beaconDriverFlatH cfg index exposed owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift query)).run before =
      (fun result => (result.1.1.1, ((result.1.1.2, result.1.2), result.2))) <$>
        ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime query).run
          before.1.1).run before.1.2).run before.2) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift, simulateQ_spec_query,
    beacon_flat_h_run]
  rfl

omit primitives in
private theorem mapped_run {A B C S Value : Type}
    {first : OracleSpec A} {second : OracleSpec B} {last : OracleSpec C}
    (inner : QueryImpl first (OracleComp second))
    (outer : QueryImpl second (StateT S (OracleComp last))) (base : QueryImpl last ProbComp)
    (query : first.Domain) (f : first.Range query → Value) (before : S) :
    simulateQ base ((simulateQ outer (simulateQ inner
      (f <$> (first.query query : OracleComp first (first.Range query))))).run before) =
      Prod.map f id <$> simulateQ base ((simulateQ outer (inner query)).run before) := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

/-- A literal non-root Beacon driver iteration continues from that step's own complete reached state. -/
theorem beacon_word_drive_nonroot_run (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) (before : BState)
    (nonroot : ∀ pending, frame.skeleton ≠ .RootKdf pending) :
    beaconWordDriveRun cfg index exposed owner oneTime world stop (fuel + 1) frame before = (do
      let actual ← beaconWordStepRun cfg index exposed owner oneTime world stop frame before
      match actual.1 with
      | .ok next => beaconWordDriveRun cfg index exposed owner oneTime world stop fuel next actual.2
      | .fail error => pure (.fail error, actual.2)
      | .div => pure (.div, actual.2)) := by
  dsimp only [beaconWordDriveRun, beaconWordStepRun]
  rw [nonroot_drive_step fuel frame nonroot]
  simp only [simulateQ_bind, StateT.run_bind]
  congr 1
  funext actual
  cases actual.1 <;> simp only [simulateQ_pure, StateT.run_pure]

/-- One supported actual Beacon step and its same-state continuation form a supported longer bounded run. -/
theorem beacon_word_drive_extend (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (fuel : Nat) (frame next : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame)
    (before middle : BState)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome × BState)
    (nonroot : ∀ pending, frame.skeleton ≠ .RootKdf pending)
    (step : (.ok next, middle) ∈ support (beaconWordStepRun cfg index exposed owner oneTime world stop frame before))
    (tail : result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop fuel next middle)) :
    result ∈ support (beaconWordDriveRun cfg index exposed owner oneTime world stop (fuel + 1) frame before) := by
  rw [beacon_word_drive_nonroot_run cfg index exposed owner oneTime world stop fuel frame before nonroot,
    mem_support_bind_iff]
  exact ⟨(.ok next, middle), step, tail⟩

omit primitives in
private theorem word_decap_step (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (request : core.option.Option (Array U8 1088#usize))
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.DecapsulationPending).ciphertext = .ok request) :
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Decapsulate ⟨state⟩, word⟩ =
      (fun reply => match reply with
        | .None => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
            ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.DecapsulationPending).resume .None)
        | .Some shared => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance shared
            ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.DecapsulationPending).resume (.Some RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero))) <$>
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.query (.decapsulate request, word) :
          OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
            (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Range (.decapsulate request, word))) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, getter,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext reply
  cases reply <;> rfl

end Generic

section Control
variable {n : Nat}
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
local notation "BState" => (RegistrationNativeBeaconFrontend.State control × EnvH) × (List (Option Handle) × StateH n control Unit Unit)

/-- Actual configured public conversion retains the original resume and complete owner/journal/observed H state in any fixed cell World. -/
theorem control_beacon_public_word_step
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (request : Array U8 32#usize)
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).public_key = .ok request)
    (before : BState) :
    let cfg := controlRuntime initial prepared
    beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.ConvertPublic ⟨state⟩, word⟩ before =
      pure (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).resume (.Some request)),
        ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.convertPublic request)}), before.2)) := by
  dsimp only [beaconWordStepRun]
  rw [word_public_step state word request getter]
  let cfg := controlRuntime initial prepared
  have normalized := mapped_run RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
    (beaconDriverFlatH cfg index exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    (.convertPublic request, word)
    (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
      ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.PublicConversionPending).resume reply)) before
  refine normalized.trans ?_
  rw [beacon_old_flat_query_run,
    control_beacon_old_convert_public initial prepared exposed owner oneTime word request before.1.1 before.1.2 before.2]
  simp only [map_pure, simulateQ_pure]
  rfl

/-- Actual saved-identity conversion retains its original Boolean resume and complete reached state. -/
theorem control_beacon_secret_word_step
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (before : BState) :
    let cfg := controlRuntime initial prepared
    beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.ConvertSecret ⟨state⟩, word⟩ before =
      pure (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.SecretConversionPending).resume true),
        ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.convertSecret .LocalIdentity)}), before.2)) := by
  dsimp only [beaconWordStepRun]
  rw [word_secret_step state word]
  let cfg := controlRuntime initial prepared
  have normalized := mapped_run RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
    (beaconDriverFlatH cfg index exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    (.convertSecret .LocalIdentity, word)
    (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
      ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.SecretConversionPending).resume reply)) before
  refine normalized.trans ?_
  rw [beacon_old_flat_query_run,
    control_beacon_old_identity initial prepared exposed owner oneTime word before.1.1 before.1.2 before.2]
  rfl

/-- Each actual saved-role DH reply retains its original ordered position and complete local/journal/observed poststate. -/
theorem control_beacon_dh_word_step
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (position : agreement.DhPosition) (request : agreement.DhRequest)
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).request = .ok request)
    (before : BState) :
    let cfg := controlRuntime initial prepared
    beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Dh ⟨state, position⟩, word⟩ before =
      pure (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).resume (beaconDhReply owner oneTime request.secret_role request.public_key)),
        ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.dh request)}), before.2)) := by
  dsimp only [beaconWordStepRun]
  rw [word_dh_step state word position request getter]
  let cfg := controlRuntime initial prepared
  have normalized := mapped_run RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
    (beaconDriverFlatH cfg index exposed owner oneTime)
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    (.dh request, word)
    (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
      ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).resume reply)) before
  refine normalized.trans ?_
  rw [beacon_old_flat_query_run,
    control_beacon_old_dh initial prepared exposed owner oneTime word request.secret_role request.public_key before.1.1 before.1.2 before.2]
  rfl

/-- The actual selected-challenge step returns the atom and retains its real provider transcript and every complete reached state coordinate. -/
theorem control_beacon_decap_word_step
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (index : Nat) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word) (before : BState)
    (handle : owner.kemHandle = (controlRuntime initial prepared).selected)
    (pair : PqxdhKemIndCca.MlKem768PublicKey × Unit)
    (found : before.2.2.1.2.1.1.keys[(controlRuntime initial prepared).selected]? = some pair)
    (getter : (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.DecapsulationPending).ciphertext =
      .ok (.Some (PqxdhAcceptedRegistration.ciphertextArray (controlRuntime initial prepared).challenge))) :
    let cfg := controlRuntime initial prepared
    let next := (RegistrationNativeSecretWordKemPool.record (.decapsulate cfg.selected cfg.challenge)
      (some RegistrationNativeSecretWord.Word.atom) before.2.2.1.2.1.1, before.2.2.1.2.1.2)
    beaconWordStepRun cfg index exposed owner oneTime world stop ⟨.Decapsulate ⟨state⟩, word⟩ before =
      pure (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance RegistrationNativeSecretWord.Word.atom
        ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.DecapsulationPending).resume
          (.Some RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero)),
        ((before.1.1, {before.1.2 with requests := before.1.2.requests ++ RegistrationWorldAgreement.recorded (.decapsulate (.Some (PqxdhAcceptedRegistration.ciphertextArray cfg.challenge)))}),
          (before.2.1, ((before.2.2.1.1, (next, before.2.2.1.2.2)), before.2.2.2)))) := by
  dsimp only [beaconWordStepRun]
  rw [word_decap_step state word _ getter]
  simp only [simulateQ_map, StateT.run_map]
  rw [simulateQ_spec_query, beacon_old_flat_query_run,
    beacon_old_decap_run (controlRuntime initial prepared).setup (controlRuntime initial prepared).selected
      (controlRuntime initial prepared).pairs (controlRuntime initial prepared).publicKey
      (controlRuntime initial prepared).challenge exposed owner oneTime word
      before.1.1 before.1.2 before.2 pair handle found]
  rfl

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconWordStepRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconWordStepRun
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconWordDriveRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beaconWordDriveRun
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_old_flat_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_old_flat_query_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_word_drive_nonroot_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_word_drive_nonroot_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_word_drive_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_word_drive_extend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_public_word_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_public_word_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_secret_word_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_secret_word_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_dh_word_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_dh_word_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_decap_word_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_beacon_decap_word_step
