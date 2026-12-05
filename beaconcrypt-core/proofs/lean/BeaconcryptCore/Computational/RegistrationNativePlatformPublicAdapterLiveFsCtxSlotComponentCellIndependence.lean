-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentClientRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling

/-! Changing only the selected eager cell's key coordinate leaves the complete directional slot interpreter and compiled CTX client unchanged. The original nonce, next chain, all other cells, roots and both lineage chains are retained. This is exact compilation independence under the existing eager-response representation, before the separate averaging/joint sampling theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedMessageKdf (response)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)

/-- An explicit selected eager-response coordinate in the SAME world, retaining its root, both starts and every other lineage table. -/
def withResponse (world : CellService.World) (direction : Direction) (prior : List FullOutput) (output : FullOutput) :
    CellService.World :=
  { world with cells := Function.update world.cells direction (prior ++ [output]) }

/-- Every selected/other material constructor is unchanged when only the selected eager key coordinate changes; known byte aliases remain known. -/
theorem slots (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World) (direction : Direction)
    (prior : List FullOutput) (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (lineage : Direction) (index : Nat) :
    slotAt crypto (withResponse world direction prior (response key nonce next)) direction prior.length lineage index =
      slotAt crypto (withResponse world direction prior (response key' nonce next)) direction prior.length lineage index := by
  by_cases same : lineage = direction
  · subst lineage
    simpa only [slotAt, withResponse, ite_true, Function.update_self] using
      RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.slots crypto (world.start direction) prior key key' nonce next index
  · simp only [slotAt, withResponse, same, ite_false, Function.update_of_ne same]

/-- Both complete lineage-chain families remain identical, including all later production cells. -/
theorem chains (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World) (direction : Direction)
    (prior : List FullOutput) (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (lineage : Direction) (index : Nat) :
    chainAt crypto ((withResponse world direction prior (response key nonce next)).start lineage)
      ((withResponse world direction prior (response key nonce next)).cells lineage) index =
      chainAt crypto ((withResponse world direction prior (response key' nonce next)).start lineage)
        ((withResponse world direction prior (response key' nonce next)).cells lineage) index := by
  by_cases same : lineage = direction
  · subst lineage
    simpa only [withResponse, Function.update_self] using
      RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.chains crypto (world.start direction) prior key key' nonce next index
  · simp only [withResponse, Function.update_of_ne same]

/-- The whole directional slot service is pointwise identical, including known-address production, all stopped/live reveals and the original root reveal. -/
theorem implementation_eq (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (prior : List FullOutput)
    (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    implementation crypto (withResponse world direction prior (response key nonce next)) stop direction prior.length =
      implementation crypto (withResponse world direction prior (response key' nonce next)) stop direction prior.length := by
  funext query
  cases query with
  | known address => rfl
  | step lineage index => simp only [implementation, slots crypto world direction prior key key' nonce next lineage index]
  | reveal lineage index => simp only [implementation, chains crypto world direction prior key key' nonce next lineage index]
  | revealRoot => rfl

/-- Exact cell/CTX compiler equality forwards the SAME original coins and CTX requests, without a sampling or crypto-independence hypothesis. -/
theorem evaluate_cells (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (prior : List FullOutput)
    (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    evaluateCells crypto (withResponse world direction prior (response key nonce next)) stop direction prior.length =
      evaluateCells crypto (withResponse world direction prior (response key' nonce next)) stop direction prior.length := by
  unfold evaluateCells cellSource
  rw [implementation_eq crypto world stop direction prior key key' nonce next]

/-- The selected key in the SAME eager response is exactly its retained first32 coordinate. -/
theorem key_at (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World) (direction : Direction)
    (prior : List FullOutput) (key : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    CellService.keyAt crypto (withResponse world direction prior (response key nonce next)) (direction, prior.length) = key := by
  have last (fallback : FullOutput) : (prior ++ [response key nonce next]).getD prior.length fallback = response key nonce next := by
    simp [List.getD_eq_getElem?_getD]
  simp only [CellService.keyAt, withResponse, Function.update_self,
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt, last]
  exact congrArg (fun value => value.1.1) (materialChainEquiv.apply_symm_apply ((key, nonce), next))

/-- The original hidden-root and lineage gate is independent of the selected message-key coordinate. The separate target-key exclusion is retained by the final key-retaining event. -/
theorem event {Result : Type} (crypto : FixedHkdfSha512NoSaltSource) (world : CellService.World) (direction : Direction)
    (prior : List FullOutput) (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput) (result : Result) :
    CellService.event crypto (withResponse world direction prior (response key nonce next)) ok span cands result =
      CellService.event crypto (withResponse world direction prior (response key' nonce next)) ok span cands result := by
  simp only [CellService.event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event,
    chains crypto world direction prior key key' nonce next]
  rfl

section Client
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R A J U : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget} {upperSpec : OracleSpec J}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (prior : List FullOutput)
variable (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput)
variable (upper : QueryImpl upperSpec (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : OracleComp upperSpec A) (upperBefore : U)
variable (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)

/-- The entire actual adaptive CTX AST, retaining all Word and counter fields, is independent of the selected eager key coordinate. Upper state, original native callbacks and every known-material alias stay literal. -/
theorem full_run :
    ClientRun.ctxRunFull cfg rootIndex target (withResponse world direction prior (response key nonce next)) stop direction prior.length
      upper work upperBefore previous ready =
      ClientRun.ctxRunFull cfg rootIndex target (withResponse world direction prior (response key' nonce next)) stop direction prior.length
        upper work upperBefore previous ready := by
  unfold ClientRun.ctxRunFull
  rw [evaluate_cells cfg.setup.source world stop direction prior key key' nonce next]

/-- Explicitly projecting the same complete upper result/state preserves the exact compilation independence. -/
theorem run :
    ClientRun.ctxRun cfg rootIndex target (withResponse world direction prior (response key nonce next)) stop direction prior.length
      upper work upperBefore previous ready =
      ClientRun.ctxRun cfg rootIndex target (withResponse world direction prior (response key' nonce next)) stop direction prior.length
        upper work upperBefore previous ready := by
  unfold ClientRun.ctxRun
  rw [full_run cfg rootIndex target world stop direction prior key key' nonce next upper work upperBefore previous ready]

/-- The literal record-ledger instance inherits the same exact selected-key-coordinate independence. -/
theorem record_run (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) A) :
    ClientRun.recordCtxRun cfg rootIndex target (withResponse world direction prior (response key nonce next)) stop direction prior.length
      previous ready bounds adversary =
      ClientRun.recordCtxRun cfg rootIndex target (withResponse world direction prior (response key' nonce next)) stop direction prior.length
        previous ready bounds adversary := by
  unfold ClientRun.recordCtxRun
  exact run cfg rootIndex target world stop direction prior key key' nonce next _ _ _ previous ready

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.withResponse' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.withResponse

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.chains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.implementation_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.implementation_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.evaluate_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.evaluate_cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.key_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.key_at

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.full_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.full_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.record_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.record_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.withResponse includes [
  Function.update]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.slots includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.slots]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.chains includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.chains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.implementation_eq includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.slots,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.chains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.evaluate_cells includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.implementation_eq]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.key_at includes [
  Equiv.apply_symm_apply]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.event includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.chains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.full_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.evaluate_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.full_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.record_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.CellIndependence.run]
