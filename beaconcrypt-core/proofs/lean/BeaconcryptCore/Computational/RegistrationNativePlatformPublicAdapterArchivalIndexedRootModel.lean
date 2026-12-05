-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot
/-! The full indexed first/capture/reveal/post template preserves retained-origin capacity directly under any separate stateful root interpretation. This is a source induction through the changed-root program, not an invariant inferred from a cryptographic comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (State RootSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape (Retains)
open RegistrationNativePlatformPublicAdapterArchivalWordAtomBound (Capacity)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
variable {n : Nat} {I KemSK E P Cache Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem quiet_no_retain
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.Quiet query) : ¬ Retains (KemSK := KemSK) query := by
  cases query with
  | inl ambient =>
    cases ambient with
    | inl native => simp [Retains]
    | inr current => cases current <;> simp_all [RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.Quiet, Retains]
  | inr kernel => simp [Retains]

private theorem post_source_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootClient.post (n := n) (source := source) (E := E) setup query).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.SourceQuiet (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.SourceQuiet]
  | inr query =>
    cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootClient.post,
      RegistrationNativePlatformPublicAdapterArchivalKemPost.free, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.SourceQuiet]

private theorem post_no_retain (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    (word (n := n) (source := source) (E := E) setup checks (.inr (.inr query))).IsQueryBoundP (Retains (KemSK := KemSK)) 0 := by
  have quiet : (word (n := n) (source := source) (E := E) setup checks (.inr (.inr query))).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.Quiet (KemSK := KemSK)) := by
    simp only [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word]
    exact RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.literal_quiet _ _ (post_source_quiet setup query)
  simpa only [not_not] using (isQueryBoundP_zero_iff _ (fun query => ¬ Retains (n := n) (source := source) (E := E) (KemSK := KemSK) query)).2
    (quiet.mono quiet_no_retain)



variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (candidate : MlKemSharedSecret) (selectedAccept : Nat)
variable (rootFactory : QueryImpl RootSpec (StateT Cache ProbComp))
abbrev Receipts := RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State

noncomputable def service : QueryImpl (Spec (n := n) (source := source))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootFactory
      (exposed selectedAccept query))) (word setup checks query)

noncomputable def plain : QueryImpl (Spec (n := n) (source := source))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate rootFactory
    (exposed selectedAccept query)) (word setup checks query)

private theorem quiet_capacity (query : (Spec (n := n) (source := source)).Domain)
    (quiet : (word (E := E) setup checks query).IsQueryBoundP (Retains (KemSK := KemSK)) 0)
    (reply : (Spec (n := n) (source := source)).Range query)
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts)
    (prior : Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((service setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory query).run before)) :
    Capacity (fun current => current.1.2.1.2.isSome) after :=
  RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_no_retain_bound _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.phase_law setup ambient selected pairs publicKey challenge candidate rootFactory (exposed selectedAccept query))
    _ quiet before after reply prior supported

/-- Every actual indexed callback, boundary read and post query preserves capacity in the changed-root source experiment on all supported results. -/
theorem query_capacity (query : (Spec (n := n) (source := source)).Domain)
    (reply : (Spec (n := n) (source := source)).Range query)
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts)
    (prior : Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((service setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory query).run before)) :
    Capacity (fun current => current.1.2.1.2.isSome) after := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simp only [service, word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word] at supported
    exact RegistrationNativePlatformPublicAdapterArchivalWordRootModel.low_capacity setup ambient selected pairs publicKey challenge candidate rootFactory
      (exposed selectedAccept (.inl (ordinal, lowQuery))) checks lowQuery reply before after prior supported
  · apply quiet_capacity setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory (.inr (.inl getQuery)) _ reply before after prior supported
    simp [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      Retains, isQueryBoundP_query_iff]
  · exact quiet_capacity setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory (.inr (.inr postQuery))
      (post_no_retain setup checks postQuery) reply before after prior supported

/-- The complete adaptive indexed first/capture/normalized-reveal/post program preserves capacity under arbitrary stateful root replies. -/
theorem program_capacity (work : OracleComp (Spec (n := n) (source := source)) Value) (reply : Value)
    (before after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts)
    (prior : Capacity (fun current => current.1.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory) work).run before)) :
    Capacity (fun current => current.1.2.1.2.isSome) after := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current => Capacity (fun state => state.1.2.1.2.isSome) current)
    _ work before prior (reply, after) supported
  intro query current ready result called
  exact query_capacity setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory query result.1 current result.2 ready called

def cold (native : Native (n := n) (source := source) (P := P)) (cache : Cache) :
    State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts :=
  ((RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, cache), ⟨none, none, []⟩)

/-- Cold changed-root execution retains at most one Server atom-origin Binding globally; no real-root invariant is transported across a switch. -/
theorem cold_atoms (work : OracleComp (Spec (n := n) (source := source)) Value) (reply : Value)
    (native : Native (n := n) (source := source) (P := P)) (cache : Cache)
    (after : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts)
    (supported : (reply, after) ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory) work).run (cold native cache))) :
    RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms after.2 ≤ 1 := by
  have prior : Capacity (fun current => current.1.2.1.2.isSome) (cold (KemSK := KemSK) native cache) := by
    simp [Capacity, cold, RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold,
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms]
  have bounded := program_capacity setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory work reply (cold native cache) after prior supported
  exact bounded.trans (by split <;> omega)

/-- Erasing private token receipts retains the complete changed-root source query, including the same root cache and native/provider state. -/
theorem query_erase (query : (Spec (n := n) (source := source)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts) :
    Prod.map id Prod.fst <$> (service setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory query).run before =
      (plain setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory query).run before.1 :=
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase _ _ before

/-- The same private receipt erasure preserves every adaptive changed-root continuation and its full operational/cache poststate. -/
theorem program_erase (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache) × Receipts) :
    Prod.map id Prod.fst <$> (simulateQ (service setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory) work).run before =
      (simulateQ (plain setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase setup checks ambient selected pairs publicKey challenge candidate selectedAccept rootFactory) work before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.query_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.query_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.program_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.program_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.cold_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.cold_atoms

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.program_erase

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel
