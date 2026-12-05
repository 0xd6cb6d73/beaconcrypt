-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore
/-! Separate the public selection of a tested witness from the private interpretation of its root reference. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness
open ratchet (RatchetChain)
open BeaconcryptCore.Refinement
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Witness depthBound)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (Kind blockedOf)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (ClientSnapshot clientKernel clientLink clientWitness)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- Only the tested control depth, public link and symbolic birth reference are needed by the selection code. -/
structure View (Root : Type) where
  scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope
  depth : Option Nat
  origin : Option (Kind × Root × Option Nat)
  linked : Option RegistrationNativePlatformPublicAdapterLiveFsWitness.Link

/-- Private source projection, used only to establish correspondence to the original byte-valued snapshot. -/
noncomputable def sourceView (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : ClientSnapshot n source) : View RatchetChain :=
  ⟨snapshot.scope, (clientKernel snapshot).map (fun current => current.refined.control.send_sequence.val),
    snapshot.origin.map (fun origin => (origin.kind, origin.root, origin.session)), clientLink crypto transcript snapshot⟩

/-- The key-free selection carries the root as an opaque reference. -/
structure Selection (budget : Budget) (Root : Type) where
  target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Target budget
  owner : Nat
  tokens : List Nat
  kind : Kind
  root : Root

/-- Selection examines only routing, public link, the test and the control counter. -/
noncomputable def select (budget : Budget) {Root Value : Type}
    (value : Value × RegistrationNativeLedger.State) (view : View Root) : Option (Selection budget Root) := do
  let position ← view.depth
  let origin ← view.origin
  let linked ← view.linked
  if value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some view.scope.handle then
    if depthFits : position < depthBound budget then
      if acceptFits : linked.accept < budget.accept then
        if creationFits : linked.creation < budget.capacity then
          some { target := { session := (⟨linked.accept, acceptFits⟩, ⟨linked.creation, creationFits⟩),
                             direction := RegistrationNativePlatformPublicAdapterLiveFsWitness.direction view.scope.handle,
                             depth := ⟨position, depthFits⟩ },
                 owner := linked.owner, tokens := [linked.session], kind := origin.1, root := origin.2.1 }
        else none
      else none
    else none
  else none

/-- Only the private final event interprets the root and computes the original byte exclusions. -/
noncomputable def realize (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    {budget : Budget} {Root : Type} (interpret : Root → RatchetChain) (selected : Selection budget Root) : Witness budget :=
  { target := selected.target, owner := selected.owner, tokens := selected.tokens,
    blocked := blockedOf crypto selected.kind (interpret selected.root) selected.target.depth.val }

noncomputable def witness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : Budget)
    {Root Value : Type} (interpret : Root → RatchetChain) (value : Value × RegistrationNativeLedger.State)
    (view : View Root) : Option (Witness budget) := (select budget value view).map (realize crypto interpret)

/-- Only the private world uses this interpretation to restore source root bytes. -/
def mapRoot {Root Other : Type} (f : Root → Other) (view : View Root) : View Other :=
  ⟨view.scope, view.depth, view.origin.map (fun origin => (origin.1, f origin.2.1, origin.2.2)), view.linked⟩

/-- Replacing a symbolic root by its private interpretation preserves the complete original byte gate, including aliases. -/
theorem witness_map (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : Budget)
    {Root Value : Type} (interpret : Root → RatchetChain) (value : Value × RegistrationNativeLedger.State) (view : View Root) :
    witness crypto budget interpret value view = witness crypto budget id value (mapRoot interpret view) := by
  rcases view with ⟨scope, depth, origin, linked⟩
  cases depth with
  | none => simp [witness, select, mapRoot]
  | some position =>
    cases origin with
    | none => simp [witness, select, mapRoot]
    | some origin =>
      cases linked with
      | none => simp [witness, select, mapRoot]
      | some linked =>
        by_cases ht : value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some scope.handle <;>
        by_cases hd : position < depthBound budget <;>
        by_cases ha : linked.accept < budget.accept <;>
        by_cases hc : linked.creation < budget.capacity <;>
        simp only [Option.map_eq_some_iff] at ht <;>
        simp [witness, select, mapRoot, realize, ht, hd, ha, hc]

/-- The source projection reproduces the original witness and exact byte gate, including all absent branches. -/
theorem source_witness (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : Budget)
    {Value : Type} (value : Value × RegistrationNativeLedger.State) (snapshot : ClientSnapshot n source)
    (history : History source KemSK) :
    witness crypto budget id value (sourceView crypto.crypto value.2.ledger.transcript snapshot) =
      clientWitness crypto budget value [snapshot] history := by
  cases hkernel : clientKernel snapshot with
  | none => simp [sourceView, witness, select, clientWitness, hkernel]
  | some kernel =>
    cases horigin : snapshot.origin with
    | none => simp [sourceView, witness, select, clientWitness, hkernel, horigin]
    | some origin =>
      cases hlink : clientLink crypto.crypto value.2.ledger.transcript snapshot with
      | none => simp [sourceView, witness, select, clientWitness, hkernel, horigin, hlink]
      | some linked =>
        by_cases ht : value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some snapshot.scope.handle <;>
        by_cases hd : kernel.refined.control.send_sequence.val < depthBound budget <;>
        by_cases ha : linked.accept < budget.accept <;>
        by_cases hc : linked.creation < budget.capacity <;>
        simp only [Option.map_eq_some_iff] at ht <;>
        simp [sourceView, witness, select, realize, clientWitness, hkernel, horigin, hlink, ht, hd, ha, hc]

/-- Once the actual live world proves the root-reference projection, the original event uses the identical witness and byte list. -/
theorem witness_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : Budget)
    {Root Value : Type} (interpret : Root → RatchetChain) (value : Value × RegistrationNativeLedger.State)
    (view : View Root) (snapshot : ClientSnapshot n source) (history : History source KemSK)
    (projected : mapRoot interpret view = sourceView crypto.crypto value.2.ledger.transcript snapshot) :
    witness crypto budget interpret value view = clientWitness crypto budget value [snapshot] history := by
  rw [witness_map, projected, source_witness]

#guard_full_output_values witness_source includes [witness_map, source_witness]

#guard_full_output_values witness includes [select, realize]
#guard_full_output_values realize includes [blockedOf]
#guard_full_output_values select excludes [blockedOf, clientKernel]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.View' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.View


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.sourceView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.sourceView


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.mapRoot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.mapRoot


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_map


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.source_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.source_witness


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_source
