-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector
/-! The indexed template runs on the actual root-aware backend with a private root collector on low callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeCollector
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
variable {n : Nat} {I KemSK E S Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def newObs (before after : Trace S) : Obs := fixedReplies (after.roots.drop before.roots.length)

noncomputable def side (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) (StateT (S × Trace S) ProbComp)
  | .inl (.inl (_ordinal, query)) => fun before =>
      (fun result => ((result.1, newObs before.2 result.2.2), result.2)) <$>
        ((low setup checks implementation query).run before)
  | .inl (.inr query) => fun before =>
      (fun result => (result.1, (result.2, before.2))) <$>
        (simulateQ implementation (liveRoot setup checks (.inl (.inr query)))).run before.1
  | .inr handle => fun before =>
      (fun result => (result.1, (result.2, before.2))) <$>
        (simulateQ implementation (liveRoot setup checks (.inr handle))).run before.1

/-- Erasing the source collector preserves every indexed service reply, private observation and actual backend. -/
theorem query_side (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (before : S × Trace S) :
    Prod.map id Prod.fst <$> ((side setup checks implementation query).run before) =
      (simulateQ implementation (liveRoot setup checks query)).run before.1 := by
  rcases query with ((⟨ordinal, query⟩ | other) | handle)
  · simpa only [side, StateT.run, Functor.map_map, newObs, Prod.map, id_eq] using
      (low_coupled setup checks implementation (ordinal, query) before).symm
  · simp only [side, StateT.run, Functor.map_map]
    change id <$> _ = _
    exact id_map _
  · simp only [side, StateT.run, Functor.map_map]
    change id <$> _ = _
    exact id_map _

/-- Every adaptive indexed program keeps its replies, observations and complete source backend when collector metadata is erased. -/
theorem program_side (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) Value) (before : S × Trace S) :
    Prod.map id Prod.fst <$> (simulateQ (side setup checks implementation) work).run before =
      (simulateQ (fun query => simulateQ implementation (liveRoot setup checks query)) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_side setup checks implementation) work before

/-- Indexed client compilation and the collected side have the same complete backend and returned observation. -/
theorem program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)) Value) (before : S × Trace S) :
    Prod.map id Prod.fst <$> (simulateQ (side setup checks implementation) work).run before =
      (simulateQ implementation (simulateQ (liveRoot setup checks) work)).run before.1 := by
  rw [← QueryImpl.simulateQ_compose]
  exact program_side setup checks implementation work before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.newObs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.query_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.query_side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.program_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.program_side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide.program_source
