-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep
import BeaconcryptCore.Computational.RawCtxSelectedMessageKey
/-! The CTX continuation keeps lineage chains as handles and the selected message key as an opaque material slot. This exact representation works for every fixed cell table, including equal known and selected byte values; uniformity is established separately at the selected eager-cell draw. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Query Reply CellSpec chainAt cellAt lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle)
open RawCtxSelectedMessageKey (Slot)

/-- The same three cell capabilities, with an unavailable selected key represented only by its retained nonce. -/
def Spec : OracleSpec Query
  | .known _ => FullOutput
  | .step _ => Slot
  | .reveal _ => Reply

abbrev Kernel := RefinedRatchet Handle Handle Slot

/-- The actual message key is confined to the world-side interpretation of the selected eager cell. -/
noncomputable def keyAt (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (target : Nat) : RootOutput :=
  (material (cellAt source start cells target)).1

noncomputable def slotAt (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (target index : Nat) : Slot :=
  if index = target then .hidden (material (cellAt source start cells index)).2
  else .known (RawCtxFreshChainCut.concreteMaterial (material (cellAt source start cells index)))

/-- Exact material interpretation uses the same source response even when other cells or known inputs alias its key. -/
theorem slot_exact (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (target index : Nat) :
    RawCtxSelectedMessageKey.interpret (keyAt source start cells target) (slotAt source start cells target index) =
      RawCtxFreshChainCut.concreteMaterial (material (cellAt source start cells index)) := by
  by_cases same : index = target
  · subst index
    simp only [slotAt, keyAt, ite_true, RawCtxSelectedMessageKey.interpret, Prod.mk.eta]
  · simp only [slotAt, same, ite_false, RawCtxSelectedMessageKey.interpret]

/-- This is a world-side interpreter, with the original read stop and known-address production callback. -/
noncomputable def implementation (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (stop target : Nat) : QueryImpl Spec ProbComp
  | .known address => pure (productionStream source.crypto address)
  | .step index => pure (slotAt source start cells target index)
  | .reveal index => pure (if index < stop then .stopped else .value (chainAt source start cells index))

/-- The executable step has no key, source, eager table or interpretation argument. -/
noncomputable def step : Handle → OracleComp Spec (Handle × Slot)
  | .known chain => do
      let output ← Spec.query (.known (RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain)))
      pure (.known (RawCtxFreshChainCut.concreteChain (nextChain output)), .known (RawCtxFreshChainCut.concreteMaterial (material output)))
  | .lineage index => do
      let value ← Spec.query (.step index)
      pure (.lineage (index + 1), value)

/-- The actual handle step preserves its full prior source/hybrid material without exposing the target key to the client. -/
theorem step_exact (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (stop target : Nat) (handle : Handle) :
    Prod.map id (RawCtxSelectedMessageKey.interpret (keyAt source start cells target)) <$>
      simulateQ (implementation source start cells stop target) (step handle) =
      simulateQ (lineageImpl source start cells stop)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step handle) := by
  cases handle with
  | known chain =>
    simp only [step, RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, implementation, lineageImpl,
      pure_bind, map_pure, Prod.map_def, id_eq, RawCtxSelectedMessageKey.interpret]
  | lineage index =>
    simp only [step, RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, implementation, lineageImpl,
      pure_bind, map_pure, Prod.map_def, id_eq, slot_exact]

/-- Existing kernel state enters as known material while every chain handle, control field and cached receive slot is retained. -/
def fromKernel (entry : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Kernel) : Kernel :=
  RawCtxMaterialInterpretation.mapRefined Slot.known entry

/-- The known lifting recovers every original kernel field for all selected keys, including equal-value cache entries. -/
theorem kernel_roundtrip (key : RootOutput) (entry : RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Kernel) :
    RawCtxMaterialInterpretation.mapRefined (RawCtxSelectedMessageKey.interpret key) (fromKernel entry) = entry :=
  RawCtxSelectedMessageKey.known_kernel key entry

#guard_full_output_values step_exact includes [slot_exact, RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step]
#guard_full_output_values step excludes [keyAt, slotAt, implementation, RawCtxSelectedMessageKey.interpret]
#guard_full_output_values kernel_roundtrip includes [RawCtxSelectedMessageKey.known_kernel]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slot_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slot_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.fromKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.fromKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.kernel_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.kernel_roundtrip
