-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessSelection
/-! The original byte witness is the realization of the exact public selection. The original eligibility decision factors into its public structural conditions and the unchanged byte freshness predicate. Missing public selections make the original decision false without asserting that the private head index is absent. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open PqxdhJointKdfGame PqxdhDeploymentInterface
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG projC witnessG)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness (Selection)
variable {source : RegistrationNativeMldsa.Source} {KemSK Value Root : Type}

/-- Realizing the selected symbolic root gives exactly the existing byte witness at the head snapshot. -/
theorem witness_selection (crypto : FixedHkdfSha512NoSaltSource) (budget : Budget)
    (interpret : Root → RatchetChain) (value : Value × RegistrationNativeLedger.State)
    (state : StateG Root source KemSK) :
    witnessG crypto budget value (projC interpret state).snapshots state.history =
      (selectionH crypto.crypto budget value state).map
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto interpret) := by
  simp only [witnessG, projC, selectionH, List.head?_map]
  cases head : state.snapshots.head? with
  | none => simp
  | some snapshot =>
    simp only [Option.map_some, Option.bind_some]
    rw [← RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView_map]
    exact (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.witness_map crypto budget interpret value _).symm

open Classical in
/-- The original session decision on a present selected witness separates the exact public and byte predicates. -/
theorem session_selected {Log : Type} (crypto : FixedHkdfSha512NoSaltSource) (budget : Budget)
    (interpret : Root → RatchetChain)
    (witness : RegistrationNativePlatformPublicAdapterLiveFsEvents.WitnessFn budget source KemSK Value Log)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State) (log : Log)
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (selected : Selection budget Root)
    (found : witness value log history = some
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto interpret selected)) :
    RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord witness filter guess winning target value log history =
      (publicGate budget filter guess target winning value history selected &&
        decide (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
          (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto interpret selected).blocked [] history)) := by
  have selectedTarget : (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize
      crypto interpret selected).target = selected.target := rfl
  have structural : RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto interpret selected) history =
      RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh (publicWitness selected) history := rfl
  cases winning <;> apply Bool.eq_iff_iff.mpr <;>
    simp [RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt, found,
      RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh, publicGate,
      selectedTarget, structural]
  all_goals aesop

open Classical in
/-- The actual byte decision factors through the same public selection on every state, including absence. -/
theorem decision_factor (crypto : FixedHkdfSha512NoSaltSource) (budget : Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (interpret : Root → RatchetChain) (value : Value × RegistrationNativeLedger.State)
    (state : StateG Root source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.decisionG crypto budget filter guess target winning
        value (projC interpret state) =
      (match selectionH crypto.crypto budget value state with
       | none => false
       | some selected => publicGate budget filter guess target winning value state.history selected &&
           decide (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.RecordFresh
             (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto interpret selected).blocked
             [] state.history) && !state.flag) := by
  change (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord (witnessG crypto budget)
    filter guess winning target value (projC interpret state).snapshots state.history && !state.flag) = _
  have witness := witness_selection crypto budget interpret value state
  cases found : selectionH crypto.crypto budget value state with
  | none =>
    rw [found] at witness
    cases winning <;>
      simp [RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord,
        RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt,
        RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt, witness]
  | some selected =>
    have present : witnessG crypto budget value (projC interpret state).snapshots state.history = some
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.realize crypto interpret selected) :=
      by simpa [found] using witness
    exact congrArg (fun decision : Bool => decision && !state.flag)
      (session_selected crypto budget interpret (witnessG crypto budget) filter guess target winning value
        (projC interpret state).snapshots state.history selected present)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.witness_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.witness_selection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.session_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.session_selected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.decision_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.decision_factor
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
