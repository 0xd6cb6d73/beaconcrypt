-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasurePayloadAbi

/-! The actual deterministic cell interpreter fixes the first-step material and successor jointly. Hidden first-opening material forces precisely Server-to-Beacon cell zero; its byte admission then uses the kept reply, while every known branch retains the actual raw reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)

/-- The actual cell implementation returns one deterministic same-chain successor and material, including the original known production stream. -/
noncomputable def actualCellStep (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) : ChainH → ChainH × Slot
  | (lineage, .known chain) =>
    let output := productionStream kdf.crypto (RawCtxSelectedParentPrivatePatch.targetAddress
      (RawCtxSelectedQueryTrace.rootVector chain))
    ((lineage, .known (RawCtxFreshChainCut.concreteChain (nextChain output))),
      .known (RawCtxFreshChainCut.concreteMaterial (material output)))
  | (lineage, .lineage index) =>
    ((lineage, .lineage (index + 1)), slotAt kdf world direction position lineage index)

/-- The exact original implemented step has no uniform draw or changed state. -/
theorem actual_cell_step_run (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat) (chain : ChainH) :
    simulateQ (implementation kdf world stop direction position +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) (step chain) =
      pure (actualCellStep kdf world direction position chain) := by
  rcases chain with ⟨lineage, handle⟩
  cases handle <;> simp only [step, actualCellStep, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, QueryImpl.add_apply_inl, implementation] <;> rfl

/-- The same actual step crosses the outer cell/known interface by literal equality, without a source or frame premise. -/
theorem evaluated_cell_step_run (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat) (chain : ChainH) :
    simulateQ (evaluateCells kdf world stop direction position) (simulateQ cellQueries (step chain)) =
      pure (actualCellStep kdf world direction position chain) := by
  rw [evaluate_cells, actual_cell_step_run, simulateQ_pure]

/-- A hidden material from the actual initialized first chain forces the exact selected site and same Server-to-Beacon successor internally. -/
theorem actual_initial_hidden_site (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (nonce : NonceOutput)
    (hidden : (actualCellStep kdf world direction position first).2 = .hidden nonce) :
    direction = .serverToBeacon ∧ position = 0 ∧
      (actualCellStep kdf world direction position first).1 = (.serverToBeacon, .lineage 1) := by
  cases reference with
  | known chain =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
      Option.some.injEq, Prod.mk.injEq] at found
    rcases found with ⟨rfl, rfl⟩
    cases hidden
  | root =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
      Option.some.injEq, Prod.mk.injEq] at found
    rcases found with ⟨rfl, rfl⟩
    change slotAt kdf world direction position .serverToBeacon 0 = .hidden nonce at hidden
    by_cases sameDirection : Direction.serverToBeacon = direction
    · by_cases samePosition : 0 = position
      · exact ⟨sameDirection.symm, samePosition.symm, rfl⟩
      · simp only [slotAt, sameDirection, ite_true,
          RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt, samePosition, ite_false] at hidden
        cases hidden
    · simp only [slotAt, sameDirection, ite_false] at hidden
      cases hidden
  | lineage lineage index => cases found

/-- Actual selected first-opening byte admission consumes only a kept whole reply; known branches keep their complete original optional Slice. -/
noncomputable def erasedMaterialCompletion {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (agreement : agreement.BeaconAgreement)
    (send receive next : ChainH) (material : Slot) (context : record.OpenFrameContext)
    (reply : PayloadAbiReply Kept material) :=
  match material, reply with
  | .hidden nonce, kept => erasedFirstReplyCompletion keep agreement send receive next (.hidden nonce) context kept
  | .known value, raw => openingInstallView direction position (InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next (.known value) context) raw)

/-- The literal initialized step supplies the selected-site and successor conditions internally for EVERY optional completion reply. -/
theorem actual_first_completion_view {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (agreement : agreement.BeaconAgreement) (context : record.OpenFrameContext)
    (reply : core.option.Option (Slice U8)) :
    openingInstallView direction position (InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening second first
        (actualCellStep kdf world direction position first).1
        (actualCellStep kdf world direction position first).2 context) reply) =
      erasedMaterialCompletion keep direction position agreement second first
        (actualCellStep kdf world direction position first).1
        (actualCellStep kdf world direction position first).2 context
        (payloadAbiReplyView keep (actualCellStep kdf world direction position first).2 reply) := by
  generalize equation : actualCellStep kdf world direction position first = derived
  rcases derived with ⟨next, materialValue⟩
  cases materialValue with
  | known value => rfl
  | hidden nonce =>
    have hidden : (actualCellStep kdf world direction position first).2 = .hidden nonce :=
      congrArg Prod.snd equation
    obtain ⟨directionEq, positionEq, nextEq⟩ :=
      actual_initial_hidden_site kdf world direction position reference first second found nonce hidden
    subst direction
    subst position
    rw [equation] at nextEq
    change next = (.serverToBeacon, .lineage 1) at nextEq
    subst next
    cases reply with
    | none => rfl
    | some input => exact first_completion_kept keep fits agreement second first 1 (.hidden nonce) context input

/-- Actual cellOpening feeds the SAME deterministic successor/material directly into its suffix, retaining the complete original local/observed Word state. -/
theorem initial_cell_opening_evaluated {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (position : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon) (context : record.OpenFrameContext)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK) :
    simulateQ (evaluateCells kdf world stop direction position)
      ((((InitialOpening.cellOpening kdf ready context).run owners).run environment).run before) =
      (match RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
        (before.2.1.1.roots ready.reference) with
      | none => pure (((.div, owners), environment), before)
      | some (first, second) =>
        let derived := actualCellStep kdf world direction position first
        simulateQ (evaluateCells kdf world stop direction position)
          ((((InitialOpening.payloadSuffix ready second first derived.1 derived.2 context).run owners).run environment).run before)) := by
  simp only [InitialOpening.cellOpening, StateT.run]
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf
      (before.2.1.1.roots ready.reference) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨first, second⟩
    simp only [simulateQ_bind]
    rw [evaluated_cell_step_run]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actualCellStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actualCellStep
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_cell_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_cell_step_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evaluated_cell_step_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evaluated_cell_step_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_hidden_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_hidden_site
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedMaterialCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedMaterialCompletion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_first_completion_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_first_completion_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_opening_evaluated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_opening_evaluated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evaluated_cell_step_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_cell_step_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_first_completion_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.actual_initial_hidden_site,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completion_kept]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_cell_opening_evaluated includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evaluated_cell_step_run]
