-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlKemPrefix
/-! Actual ordinary driver queries retain the incoming observation list and the complete reached H state. These exact local run equations compose the original bounded agreement phases with the internally proved callback reply laws; no whole-driver success is a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
section Generic
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat)

/-- The exact actual ordinary driver query keeps the current observations and its own complete callback poststate. -/
theorem server_old_query_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : List (Option Handle) × StateH n source P KemSK) :
    (simulateQ
      (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift query)).run before =
      (fun actual => (actual.1, (before.1, actual.2))) <$>
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
          cfg.challenge exposed query).run before.2) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift, simulateQ_spec_query]
  exact RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run _ before

/-- Interpreting the same actual ordinary driver query in any cell World retains its complete observed callback poststate. -/
theorem server_old_query_world_run
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : List (Option Handle) × StateH n source P KemSK) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed index)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift query)).run before) =
      (fun actual => (actual.1, (before.1, actual.2))) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
          ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
            cfg.publicKey cfg.challenge exposed query).run before.2) :=
  (congrArg (simulateQ
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins))
    (server_old_query_run cfg exposed index query before)).trans (simulateQ_map _ _ _)

end Generic

/-- Every literal non-root bounded-drive clause executes one original Word step and continues from that actual result. -/
theorem nonroot_drive_step (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (nonroot : ∀ pending, frame.skeleton ≠ .RootKdf pending) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive (fuel + 1) frame = (do
      let result ← simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)
      match result with
      | .ok next => RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel next
      | .fail error => pure (.fail error)
      | .div => pure .div) := by
  rcases frame with ⟨phase, word⟩
  cases phase <;> first | rfl | exact False.elim (nonroot _ rfl)

private theorem mapped_query_world_run {A B C S Value : Type}
    {first : OracleSpec A} {second : OracleSpec B} {last : OracleSpec C}
    (inner : QueryImpl first (OracleComp second))
    (outer : QueryImpl second (StateT S (OracleComp last))) (base : QueryImpl last ProbComp)
    (query : first.Domain) (f : first.Range query → Value) (before : S) :
    simulateQ base ((simulateQ outer (simulateQ inner
      (f <$> (first.query query : OracleComp first (first.Range query))))).run before) =
      Prod.map f id <$> simulateQ base ((simulateQ outer (inner query)).run before) := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

private theorem generate_step (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word) :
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

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- The actual first generation step reaches the original Encapsulate phase with its own sampled scalar and complete reached state. -/
theorem control_generate_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame ×
      (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed index)
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.GenerateEphemeral ⟨state⟩, word⟩))).run before)) →
    ∃ scalar, result.1 = .ok ⟨.Encapsulate ⟨{RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with
          ephemeral_public_key := PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar)}⟩, word⟩ ∧
      result.2.2.1.1.server.world.auxiliary = ⟨some scalar⟩ ∧ result.2.1 = before.1 := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  rw [generate_step] at supported
  have normalized := mapped_query_world_run
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
    (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed index)
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    (.generate .ServerEphemeral, word)
    (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word
      ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state
        RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero⟩ : agreement.EphemeralPending).resume reply)) before
  have mappedSupported := (congrArg (fun work => result ∈ support work) normalized).mp supported
  obtain ⟨observed, observedMember, rfl⟩ := OracleComp.mem_support_map_peel _ _ mappedSupported
  have reachedSupported := (congrArg (fun work => observed ∈ support work)
    (server_old_query_world_run cfg exposed index world stop (.generate .ServerEphemeral, word) before)).mp observedMember
  obtain ⟨actual, actualMember, rfl⟩ := OracleComp.mem_support_map_peel _ _ reachedSupported
  clear normalized supported mappedSupported observedMember reachedSupported
  have generated : (actual.1, actual.2.1.1.server.world.auxiliary) ∈ support
      ((fun scalar => (.Some (PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey scalar)),
        (⟨some scalar⟩ : RegistrationServerRoleBackend.State))) <$> PqxdhJointGapDh.sampleScalar) := by
    rw [← control_old_generate initial prepared exposed world stop word before.2, support_map]
    exact ⟨actual, actualMember, rfl⟩
  obtain ⟨scalar, _sampled, same⟩ := OracleComp.mem_support_map_peel _ _ generated
  have reply := congrArg Prod.fst same
  have stored := congrArg Prod.snd same
  refine ⟨scalar, ?_, stored, rfl⟩
  dsimp only [Prod.map, id_eq]
  rw [reply]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_query_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_query_world_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_query_world_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.nonroot_drive_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.nonroot_drive_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_generate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_generate_step
