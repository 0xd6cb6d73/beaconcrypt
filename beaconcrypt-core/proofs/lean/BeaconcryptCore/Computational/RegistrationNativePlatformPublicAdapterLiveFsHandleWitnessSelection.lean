-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessDefinitions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceHeadIndex
/-! Successful public selection retains the exact head snapshot origin and sending direction. The source joint invariant supplies the original owner kind, while the head constructor agrees with the original selected private index. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness (Selection View)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {source : RegistrationNativeMldsa.Source} {KemSK Value Root : Type}

/-- An actual successful select keeps its origin kind/root and the captured scope's sending direction. -/
theorem select_fields (budget : Budget) (value : Value × RegistrationNativeLedger.State) (view : View Root)
    (selected : Selection budget Root)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select budget value view = some selected) :
    ∃ origin, view.origin = some origin ∧ selected.kind = origin.1 ∧ selected.root = origin.2.1 ∧
      selected.target.direction = RegistrationNativePlatformPublicAdapterLiveFsWitness.direction view.scope.handle := by
  cases depth : view.depth with
  | none => simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select, depth] at found
  | some position =>
    cases origin : view.origin with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select, depth, origin] at found
    | some birth =>
      cases link : view.linked with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select, depth, origin, link] at found
      | some linked =>
        by_cases test : value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some view.scope.handle <;>
        by_cases bounded : position < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget <;>
        by_cases accept : linked.accept < budget.accept <;>
        by_cases created : linked.creation < budget.capacity
        all_goals simp [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select,
          depth, origin, link, test, bounded, accept, created] at found
        cases found
        exact ⟨birth, rfl, rfl, rfl, rfl⟩

/-- Selection comes from the literal first snapshot and its retained origin, including all public routing failures. -/
theorem selection_data (crypto : Pqxdh.Crypto) (budget : Budget)
    (value : Value × RegistrationNativeLedger.State) (state : StateG Root source KemSK)
    (selected : Selection budget Root) (found : selectionH crypto budget value state = some selected) :
    ∃ snapshot, state.snapshots.head? = some snapshot ∧ ∃ info, snapshot.origin = some info ∧
      selected.kind = info.kind ∧ selected.root = info.root ∧
      selected.target.direction = RegistrationNativePlatformPublicAdapterLiveFsWitness.direction snapshot.scope.handle := by
  unfold selectionH at found
  obtain ⟨snapshot, head, selectedAt⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨origin, originAt, kind, root, direction⟩ := select_fields budget value _ selected selectedAt
  change snapshot.origin.map (fun info => (info.kind, info.root, info.session)) = some origin at originAt
  obtain ⟨info, retained, same⟩ := Option.map_eq_some_iff.mp originAt
  subst origin
  exact ⟨snapshot, head, info, retained, kind, root, direction⟩

/-- The original source owner-kind invariant identifies the same sending half as public selection. -/
theorem selection_direction (crypto : Pqxdh.Crypto) (budget : Budget)
    (value : Value × RegistrationNativeLedger.State) (state : StateG Root source KemSK)
    (kinds : RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ClientKinds state)
    (selected : Selection budget Root) (found : selectionH crypto budget value state = some selected) :
    kindDirection selected.kind = selected.target.direction := by
  obtain ⟨snapshot, head, info, retained, kind, _, direction⟩ := selection_data crypto budget value state selected found
  have original := kinds.snapshots snapshot (List.mem_of_head? head) info retained
  rw [kind, original, direction]
  cases snapshot.scope.handle <;> rfl

/-- On a successful select, the selected root constructor is exactly the head-origin constructor used by p. -/
theorem selection_root (crypto : Pqxdh.Crypto) (budget : Budget)
    (value : Value × RegistrationNativeLedger.State) (state : StateG Handle source KemSK)
    (selected : Selection budget Handle) (found : selectionH crypto budget value state = some selected) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.HeadRootH state ↔ selected.root = .root := by
  obtain ⟨snapshot, head, info, retained, _, root, _⟩ := selection_data crypto budget value state selected found
  constructor
  · rintro ⟨other, otherHead, otherInfo, otherOrigin, isRoot⟩
    rw [head] at otherHead
    cases otherHead
    rw [retained] at otherOrigin
    cases otherOrigin
    exact root.trans isRoot
  · intro isRoot
    exact ⟨snapshot, head, info, retained, root.symm.trans isRoot⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.select_fields' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.select_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_data
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_direction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_direction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_root
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
