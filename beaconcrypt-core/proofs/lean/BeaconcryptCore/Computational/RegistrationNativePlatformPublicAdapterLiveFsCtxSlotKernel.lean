-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe

/-! The selected directional cell carries an opaque message-material slot. Known chains keep their actual production replies, and every root or chain read keeps the original direction-indexed stop. The executable step has no selected key or source interpretation argument. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Reply cellAt chainAt)
open RawCtxSelectedMessageKey (Slot interpret)

/-- The original cell query constructors, with only step material replaced by an opaque slot. -/
def Spec : OracleSpec RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Query
  | .known _ => FullOutput
  | .step _ _ => Slot
  | .reveal _ _ => Reply
  | .revealRoot => Reply

/-- Directional chain handles and complete cached slot state. -/
abbrev Kernel := RefinedRatchet RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot

/-- Exact selected-key coordinate in the original directional world. -/
theorem keyAt_ctx (source : FixedHkdfSha512NoSaltSource) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (target : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt source world (direction, target) =
      RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt source (world.start direction) (world.cells direction) target := rfl

/-- Only the selected constructor position becomes hidden; equal known values remain known. -/
noncomputable def slotAt (source : FixedHkdfSha512NoSaltSource) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (target : Nat) (lineage : Direction) (index : Nat) : Slot :=
  if lineage = direction then RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt source (world.start lineage) (world.cells lineage) target index
  else .known (RawCtxFreshChainCut.concreteMaterial
    (material (cellAt source (world.start lineage) (world.cells lineage) index)))

/-- The slot interpretation returns the complete actual material at the same physical coordinate. -/
theorem slot_exact (source : FixedHkdfSha512NoSaltSource) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (direction : Direction) (target : Nat) (lineage : Direction) (index : Nat) :
    interpret (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt source world (direction, target))
      (slotAt source world direction target lineage index) =
      RawCtxFreshChainCut.concreteMaterial
        (material (cellAt source (world.start lineage) (world.cells lineage) index)) := by
  by_cases same : lineage = direction
  · simpa only [slotAt, same, ↓reduceIte, keyAt_ctx] using
      RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slot_exact source
        (world.start direction) (world.cells direction) target index
  · simp only [slotAt, same, ite_false, interpret]

/-- The world-side cell interpreter keeps every original non-material reply and read stop. -/
noncomputable def implementation (source : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (target : Nat) : QueryImpl Spec ProbComp
  | .known address => pure (productionStream source.crypto address)
  | .step lineage index => pure (slotAt source world direction target lineage index)
  | .reveal lineage index => pure
      (if index < stop lineage then .stopped
       else .value (chainAt source (world.start lineage) (world.cells lineage) index))
  | .revealRoot => pure (if ∃ lineage, stop lineage ≠ 0 then .stopped else .value world.root)

/-- A directional kernel step retains the original chain constructor and ordinal. -/
noncomputable def step : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH →
    OracleComp (Spec + unifSpec)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot)
  | (direction, .known chain) => do
      let output ← (Spec + unifSpec).query
        (.inl (.known (RawCtxSelectedParentPrivatePatch.targetAddress
          (RawCtxSelectedQueryTrace.rootVector chain))))
      pure ((direction, .known (RawCtxFreshChainCut.concreteChain (nextChain output))),
        .known (RawCtxFreshChainCut.concreteMaterial (material output)))
  | (direction, .lineage index) => do
      let value ← (Spec + unifSpec).query (.inl (.step direction index))
      pure ((direction, .lineage (index + 1)), value)

/-- Projecting the actual directional slot step gives the original handle step with both chain and material intact. -/
theorem step_exact (source : FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (direction : Direction) (target : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    Prod.map id (interpret
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt source world (direction, target))) <$>
      simulateQ (implementation source world stop direction target + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins) (step chain) =
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep chain) := by
  obtain ⟨lineage, handle⟩ := chain
  cases handle <;> simp only [step,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.lineageCells,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
    simulateQ_bind, simulateQ_map, simulateQ_spec_query, simulateQ_pure,
    implementation, RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl,
    QueryImpl.add_apply_inl, pure_bind, map_pure, Prod.map_def, id_eq]
  all_goals first | rfl | rw [slot_exact]

/-- Interpret all cached materials while retaining exact directional chains and control. -/
def projectKernel (key : RootOutput) (entry : Kernel) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH :=
  RawCtxMaterialInterpretation.mapRefined (interpret key) entry

/-- Existing kernel material remains known, including aliases of the selected key. -/
def fromKernel (entry : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) : Kernel :=
  RawCtxMaterialInterpretation.mapRefined Slot.known entry

/-- The known embedding preserves every field of the original directional kernel. -/
theorem kernel_roundtrip (key : RootOutput)
    (entry : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) :
    projectKernel key (fromKernel entry) = entry := RawCtxSelectedMessageKey.known_kernel key entry

/-- The exact total tagged lookup on the directional slot kernel. -/
noncomputable def skipped (entry : Kernel) (sequence : Std.U64) : core.option.Option Slot :=
  (refined_receive_key_total entry sequence).choose

/-- The chosen lookup is the original extracted operation, with all absent and tag-failure cases. -/
theorem skipped_exact (entry : Kernel) (sequence : Std.U64) :
    refined_receive_key entry sequence = .ok (skipped entry sequence) :=
  (refined_receive_key_total entry sequence).choose_spec

/-- The actual handle read commutes with slot interpretation for every directional cache state. -/
theorem skipped_source (key : RootOutput) (entry : Kernel) (sequence : Std.U64) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.skippedH (projectKernel key entry) sequence =
      RawCtxMaterialInterpretation.mapOption (interpret key) (skipped entry sequence) := by
  have actual := (refined_receive_key_total (projectKernel key entry) sequence).choose_spec
  change refined_receive_key (RawCtxMaterialInterpretation.mapRefined (interpret key) entry) sequence =
    .ok (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.skippedH (projectKernel key entry) sequence) at actual
  rw [RawCtxMaterialInterpretation.receive_key_map, skipped_exact,
    RawCtxMaterialInterpretation.rust_map_ok] at actual
  exact (RustM.ok.inj actual).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.keyAt_ctx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.keyAt_ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.implementation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.fromKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.fromKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.kernel_roundtrip

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.skipped_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slot_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.slotAt,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.implementation,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]
