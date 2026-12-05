-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot
/-! One actual low callback updates symbolic birth references and first-test snapshots together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep
open ratchet (RatchetChain)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Roots mapRoots toObs)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot mapSnapshot sourceSnapshot)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster roster)
open RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore (clientKernel)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

structure State (Root : Type) where
  roots : Roots Root
  snapshots : List (Snapshot Root)

def Related {Root : Type} (interpret : Root → RatchetChain) (symbolic : State Root) (actual : ClientState n source KemSK) : Prop :=
  mapRoots interpret symbolic.roots = actual.roots ∧ symbolic.snapshots.map (mapSnapshot interpret) = actual.snapshots.map sourceSnapshot

/-- Use the same previous roots for test capture, then apply the actual Build/Finish birth update. -/
noncomputable def step {Root : Type} (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Root))
    (tokens : Nat → Option Root) (depth : Option Nat) (entries : Roster) (before : State Root) : State Root :=
  ⟨RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update query reply obs tokens before.roots,
   RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note currentScope query depth entries before.roots before.snapshots⟩

/-- The actual low-step rule preserves the symbolic/source relation for all query and failure branches. -/
theorem step_source {Root : Type} (interpret : Root → RatchetChain) (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Root))
    (tokens : Nat → Option Root) (depth : Option Nat) (entries : Roster)
    (opening : RegistrationNativeKemServerState.State n source) (symbolic : State Root) (actual : ClientState n source KemSK)
    (related : Related interpret symbolic actual)
    (token_source : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.TokenRelated interpret query tokens opening)
    (roster_source : entries = roster opening.beacons)
    (depth_source : ∀ scope : Scope, currentScope = some scope → depth =
      (clientKernel ⟨scope, opening, none⟩).map (fun current => current.refined.control.send_sequence.val)) :
    Related interpret (step currentScope query reply obs tokens depth entries symbolic)
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply (toObs interpret obs) opening actual) := by
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update_source_local interpret query reply obs tokens opening symbolic.roots token_source |>.trans (by rw [related.1]; rfl)
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note_source interpret currentScope query depth entries symbolic.roots symbolic.snapshots opening actual related.2 related.1 roster_source depth_source

/-- Read only the currently tested owner's public send counter from the symbolic World. -/
def testedDepth (currentScope : Option Scope) (frontend : RegistrationNativePublicFrontend.State source)
    (world : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel) : Option Nat :=
  currentScope.bind fun scope => RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepth.depth frontend world
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle)

/-- At a restored source opening, actual owner routing discharges the tested-depth projection internally. -/
theorem step_restored {Root : Type} (interpret : Root → RatchetChain) (currentScope : Option Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Root))
    (tokens : Nat → Option Root) (symbolic : State Root) (actual : ClientState n source KemSK)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start key : PqxdhSecretInputKdf.RootOutput) (cells : List PqxdhFullSecretInputKdf.FullOutput)
    (world : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel)
    (related : Related interpret symbolic actual)
    (token_source : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.TokenRelated interpret query tokens
      (RegistrationNativeKemServerState.project (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) world)}))) :
    let opening := RegistrationNativeKemServerState.project (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) world)})
    Related interpret (step currentScope query reply obs tokens (testedDepth currentScope frontend world) (roster opening.beacons) symbolic)
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply (toObs interpret obs) opening actual) := by
  apply step_source interpret currentScope query reply obs tokens _ _ _ symbolic actual related token_source rfl
  intro scope found
  subst currentScope
  simp only [testedDepth, Option.bind_some]
  exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot.depth_at_snapshot scope privateRoots scalar frontend backend crypto start key cells world none).symm

#guard_full_output_values step_restored includes [step_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessDepthSnapshot.depth_at_snapshot]
#guard_full_output_values testedDepth excludes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native, RawCtxSelectedMessageKey.interpret]

#guard_full_output_values step_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update_source_local, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note_source]
#guard_full_output_values step excludes [RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf, clientKernel]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.State' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.State


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.Related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.Related


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step_source


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.testedDepth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.testedDepth


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step_restored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step_restored
