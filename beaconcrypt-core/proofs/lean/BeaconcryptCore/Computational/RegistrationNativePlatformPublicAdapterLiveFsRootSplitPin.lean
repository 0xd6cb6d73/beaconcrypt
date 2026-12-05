-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs
import BeaconcryptCore.Computational.PqxdhRegistrationJointKemSecondEntryTable
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/-! Uniform lazy roots allow eager sampling of one fresh coordinate at the level of distributions. The counter remains private and cached replies are unchanged. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit
open PqxdhSecretInputKdf (RootOutput)
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec RootOracle)
open RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs (RootCache pinImpl)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (uniformRun logged finIndex)

noncomputable def uniformIndexed : QueryImpl RootSpec (StateT RootCache ProbComp) :=
  PqxdhRegistrationJointKemSecondEntry.indexedImpl (fun _ => $ᵗ RootOutput)

theorem uniformIndexed_query (query : RootSpec.Domain) (state : RootCache) :
    Prod.map id Prod.fst <$> (uniformIndexed query).run state =
      (PqxdhCorrelatedExpandHybrid.uniformImpl query).run state.1 := by
  change _ = (PqxdhRegistrationJointKemSecondEntry.lazyImpl query).run state.1
  rcases query with coin | point
  · simp [uniformIndexed, PqxdhRegistrationJointKemSecondEntry.indexedImpl,
      PqxdhRegistrationJointKemSecondEntry.lazyImpl]
  · rcases state with ⟨cache, count⟩
    cases hit : cache point with
    | none =>
      simp [uniformIndexed, PqxdhRegistrationJointKemSecondEntry.indexedImpl,
        PqxdhRegistrationJointKemSecondEntry.lazyImpl, hit]
    | some answer =>
      simp [uniformIndexed, PqxdhRegistrationJointKemSecondEntry.indexedImpl,
        PqxdhRegistrationJointKemSecondEntry.lazyImpl, hit]

theorem uniformIndexed_run {A : Type} (client : OracleComp RootSpec A)
    (cache : RootOracle.QueryCache) (count : Nat) :
    (simulateQ uniformIndexed client).run' (cache, count) =
      (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl client).run' cache :=
  OracleComp.run'_simulateQ_eq_of_query_map_eq uniformIndexed PqxdhCorrelatedExpandHybrid.uniformImpl
    Prod.fst uniformIndexed_query client (cache, count)

theorem indexed_pin (index : Nat) (root : RootOutput) :
    PqxdhRegistrationJointKemSecondEntry.indexedImpl
      (PqxdhRegistrationJointKemSecondEntry.pin index root (fun _ => $ᵗ RootOutput)) = pinImpl index root := by
  funext query state
  rcases query with coin | point
  · rfl
  · rcases state with ⟨cache, count⟩
    cases hit : cache point with
    | some answer =>
      simp [PqxdhRegistrationJointKemSecondEntry.indexedImpl, pinImpl, StateT.mk, hit]
    | none =>
      by_cases chosen : count = index
      · simp [PqxdhRegistrationJointKemSecondEntry.indexedImpl,
          PqxdhRegistrationJointKemSecondEntry.pin, pinImpl, StateT.mk, hit, chosen]
      · simp [PqxdhRegistrationJointKemSecondEntry.indexedImpl,
          PqxdhRegistrationJointKemSecondEntry.pin, pinImpl, StateT.mk, hit, chosen]

theorem uniform_pinned {A : Type} (client : OracleComp RootSpec A) (index : Nat)
    (cache : RootOracle.QueryCache) :
    (simulateQ PqxdhCorrelatedExpandHybrid.uniformImpl client).run' cache =ᵈ
      (do
        let root ← $ᵗ RootOutput
        (simulateQ (pinImpl index root) client).run' (cache, 0)) := by
  have eager := (PqxdhRegistrationJointKemSecondEntry.indexed_eager
    (D := Message) (fun _ => $ᵗ RootOutput) index client (cache, 0)).map Prod.fst
  have expressed : (simulateQ uniformIndexed client).run' (cache, 0) =ᵈ
      (do
        let root ← $ᵗ RootOutput
        (simulateQ (pinImpl index root) client).run' (cache, 0)) := by
    simpa only [uniformIndexed, StateT.run'_eq, map_bind, indexed_pin] using eager
  rw [uniformIndexed_run] at expressed
  exact expressed

noncomputable def restrictIndex {N : Nat} (index : Fin N)
    (point : (Bool × Option Message) × List Message) : Bool :=
  point.1.1 && decide (point.1.2.bind (fun message => finIndex N message point.2) = some index)

theorem root_pin_client {N : Nat} (client : OracleComp RootSpec (Bool × Option Message)) (index : Fin N) :
    restrictIndex index <$> uniformRun (logged client) =ᵈ
      (do
        let root ← $ᵗ RootOutput
        restrictIndex index <$> (simulateQ (pinImpl index.val root) (logged client)).run' (∅, 0)) := by
  have projected := (uniform_pinned (logged client) index.val ∅).map (restrictIndex index)
  simpa only [uniformRun, map_bind] using projected
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexed_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexed_pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_pinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_pinned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.restrictIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.restrictIndex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_pinned includes [
  BeaconcryptCore.Computational.PqxdhRegistrationJointKemSecondEntry.indexed_eager,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniformIndexed_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexed_pin]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_pin_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.uniform_pinned]
