-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFree
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily
/-! Internal indexed template routes carrying observed callback replies. The external adversary must not receive these observations; that lowering is a separate obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
variable {n : Nat} {I KemSK E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev IndexedLow : OracleSpec (Nat × Low.Domain) := fun query => Low.Range query.2 × Obs
abbrev RevealSpec (KemSK : Type) := Nat →ₒ Option KemSK
abbrev Spec := IndexedLow + (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
  RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post) + RevealSpec KemSK

/-- The selected Accept ordinal exposes its low callback; getter/post are exposed and pool reveals are not. -/
def exposed (selectedAccept : Nat) : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Bool
  | .inl (.inl (ordinal, _)) => decide (ordinal = selectedAccept)
  | .inl (.inr _) => true
  | .inr _ => false

noncomputable def liveRoot (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => (simulateQ observeRoot (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query.2)).run []
  | .inl (.inr (.inl _)) => RegistrationNativePlatformPublicAdapterArchivalRootClient.get
  | .inl (.inr (.inr query)) => RegistrationNativePlatformPublicAdapterArchivalRootClient.post setup query
  | .inr handle => simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK).query (.inr (.inl (.reveal handle))))

noncomputable def liveWord (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl (.inl query) => (simulateQ observeWord (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query.2)).run []
  | .inl (.inr query) => RegistrationNativePlatformPublicAdapterArchivalWordClient.word setup checks (.inr query)
  | .inr handle => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))

/-- The root-side callback returns its original result when private observations are forgotten. -/
theorem root_low_forget (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : Nat × Low.Domain) :
    Prod.fst <$> liveRoot (n := n) (source := source) (E := E) setup checks (.inl (.inl query)) =
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query.2 :=
  root_observe_erase _ []

/-- The word-side callback returns its original result when private observations are forgotten. -/
theorem word_low_forget (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : Nat × Low.Domain) :
    Prod.fst <$> liveWord (n := n) (source := source) (E := E) setup checks (.inl (.inl query)) =
      RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query.2 :=
  word_observe_erase _ []

/-- The root callback also erases to the original KEM-source low callback. -/
theorem root_low_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : Nat × Low.Domain) :
    Prod.fst <$> simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (liveRoot (n := n) (source := source) (E := E) setup checks (.inl (.inl query))) =
      RegistrationNativePlatformPublicAdapterArchivalKemSource.free (setup := setup) (checks := checks) query.2 := by
  rw [← simulateQ_map, root_low_forget, RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_real]

/-- Get and post use the existing archival indexed root route unchanged. -/
theorem root_nonlow (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain) :
    liveRoot (n := n) (source := source) (E := E) setup checks (.inl (.inr query)) =
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root setup checks (.inr query) := by
  cases query with
  | inl query => rfl
  | inr query => simp only [liveRoot, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.actual]

/-- Get and post use the existing archival indexed word route unchanged. -/
theorem word_nonlow (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain) :
    liveWord (n := n) (source := source) (E := E) setup checks (.inl (.inr query)) =
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word setup checks (.inr query) := by
  cases query with
  | inl query => rfl
  | inr query => simp only [liveWord, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word,
      QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query]

/-- Root erasure leaves the original KEM pool reveal query, including its optional reply. -/
theorem root_reveal_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (handle : Nat) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (liveRoot (n := n) (source := source) (E := E) setup checks (.inr handle)) =
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK).query (.inr (.inl (.reveal handle))) := by
  exact RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real setup _

/-- Observing word callbacks preserves every source-admission predicate. -/
theorem word_observe_admitted {Value : Type}
    (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (predicate : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop)
    (past : Obs) (admitted : work.AllQueriesSatisfy predicate) :
    ((simulateQ observeWord work).run past).AllQueriesSatisfy predicate := by
  classical
  apply (isQueryBoundP_zero_iff _ predicate).1
  exact word_observe_bound work (fun q => ¬ predicate q) 0 past ((isQueryBoundP_zero_iff _ predicate).2 admitted)

/-- Every word route retains the existing root-request admission condition. -/
theorem word_query_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    (liveWord (n := n) (source := source) (E := E) setup checks query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)) := by
  rcases query with ((⟨ordinal, low⟩ | (get | post)) | handle)
  · apply word_observe_admitted
    simpa only [simulateQ_spec_query] using
      RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted (n := n) (source := source) (E := E)
        setup checks (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query low)
  · rw [word_nonlow]
    exact RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_admitted setup checks (.inr (.inl get))
  · rw [word_nonlow]
    exact RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_admitted setup checks (.inr (.inr post))
  · simp [liveWord, RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted]

/-- The word reveal is the literal existing word-pool reveal query. -/
theorem word_reveal (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (handle : Nat) :
    liveWord (n := n) (source := source) (E := E) setup checks (.inr handle) =
      (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl (.reveal handle)))))) := rfl
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_low_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_low_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_low_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_low_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_low_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_nonlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_nonlow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_nonlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_nonlow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_reveal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.root_reveal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_observe_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_observe_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_query_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_reveal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_reveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
