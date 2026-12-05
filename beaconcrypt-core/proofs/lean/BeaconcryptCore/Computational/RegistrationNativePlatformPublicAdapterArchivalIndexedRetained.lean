-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity
/-! The actual ordinal-indexed whole callback program preserves one concrete retained Server atom origin from cold source initialization. Private token/root receipts are joint with the actual native/provider run; no byte/root/material injectivity is inferred. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State)
open RegistrationNativePlatformPublicAdapterArchivalWordAtomBound (Capacity)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape (Retains)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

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
variable (selectedAccept : Nat) (candidate : MlKemSharedSecret)

noncomputable def service : QueryImpl (Spec (n := n) (source := source))
    (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query)))
    (word setup checks query)

private theorem quiet_capacity (query : (Spec (n := n) (source := source)).Domain)
    (quiet : (word (E := E) setup checks query).IsQueryBoundP (Retains (KemSK := KemSK)) 0)
    (reply : (Spec (n := n) (source := source)).Range query)
    (before after : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after :=
  RegistrationNativePlatformPublicAdapterArchivalWordAtomBound.program_no_retain_bound _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.phase_law setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    _ quiet before after reply bounded supported

/-- The exact actual indexed callback, native boundary read or adaptive post query preserves the shared retained occurrence capacity, on every supported result. -/
theorem query_capacity (query : (Spec (n := n) (source := source)).Domain)
    (reply : (Spec (n := n) (source := source)).Range query)
    (before after : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simp only [service, word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word] at supported
    exact RegistrationNativePlatformPublicAdapterArchivalWordModeCapacity.low_capacity setup ambient selected pairs publicKey challenge candidate
      (exposed selectedAccept (.inl (ordinal, lowQuery))) checks lowQuery reply before after bounded supported
  · apply quiet_capacity setup checks ambient selected pairs publicKey challenge selectedAccept candidate (.inr (.inl getQuery)) _ reply before after bounded supported
    simp [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      Retains, isQueryBoundP_query_iff]
  · exact quiet_capacity setup checks ambient selected pairs publicKey challenge selectedAccept candidate (.inr (.inr postQuery))
      (post_no_retain setup checks postQuery) reply before after bounded supported


/-- The same retained occurrence capacity holds through the complete arbitrary adaptive indexed template, including capture and post queries. -/
theorem program_capacity (work : OracleComp (Spec (n := n) (source := source)) Value) (reply : Value)
    (before after : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (bounded : Capacity (fun current => current.2.1.2.isSome) before)
    (supported : (reply, after) ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before)) :
    Capacity (fun current => current.2.1.2.isSome) after := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query _ (fun current => Capacity (fun state => state.2.1.2.isSome) current)
    _ work before bounded (reply, after) supported
  intro query current prior result called
  exact query_capacity setup checks ambient selected pairs publicKey challenge selectedAccept candidate query result.1 current result.2 prior called

def cold (native : Native (n := n) (source := source) (P := P)) : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State :=
  (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native, ⟨none, none, []⟩)

/-- Cold actual source execution retains at most one Server atom-origin binding globally, through every successful, failed and refused callback and the full later observation. -/
theorem cold_atoms (work : OracleComp (Spec (n := n) (source := source)) Value) (reply : Value)
    (native : Native (n := n) (source := source) (P := P))
    (after : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (supported : (reply, after) ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native))) :
    RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms after.2 ≤ 1 := by
  have prior : Capacity (fun current => current.2.1.2.isSome) (cold (KemSK := KemSK) native) := by
    simp [Capacity, cold, RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold,
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms]
  have bounded := program_capacity setup checks ambient selected pairs publicKey challenge selectedAccept candidate work reply (cold native) after prior supported
  exact bounded.trans (by split <;> omega)

/-- Private original Word/token receipts keep the exact full indexed source result and native/provider poststate when erased. -/
theorem query_erase (query : (Spec (n := n) (source := source)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State) :
    Prod.map id Prod.fst <$> (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.real setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before.1 :=
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase _ _ before

/-- The same complete ordinary indexed source execution jointly carries the original pre-clear descriptors and native token history, without an extra query or caller whole-run relation. -/
theorem program_erase (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK) × State) :
    Prod.map id Prod.fst <$> (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.real setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work before


/-- Every supported complete plain Word/native source result has the same actual private token/root receipt execution and at most one retained Server atom origin. This existential receipt is constructed from exact operational erasure. -/
theorem program_lift (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P))
    (result : Value × WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.real setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native))) :
    ∃ receipts : State,
      (result.1, (result.2, receipts)) ∈ support
        ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms receipts ≤ 1 := by
  have erased := program_erase setup checks ambient selected pairs publicKey challenge selectedAccept candidate work (cold native)
  simp only [cold] at erased
  rw [← erased] at supported
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ supported
  have restore : (result.1, (result.2, actual.2.2)) = actual := by rw [same]; rfl
  refine ⟨actual.2.2, ?_, ?_⟩
  · rw [restore]
    exact called
  · exact cold_atoms setup checks ambient selected pairs publicKey challenge selectedAccept candidate work actual.1 native actual.2 called


/-- Every supported actual native/provider indexed source result jointly lifts to its original Word/token receipts and at most one Server atom origin. Full operational projection is proved locally; no caller representation, normality, success or root-injectivity premise is required. -/
theorem actual_lift (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P))
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate
          (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native)))) :
    ∃ (wordAfter : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (receipts : State),
      (result.1, (wordAfter, receipts)) ∈ support
        ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordAfter = result.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms receipts ≤ 1 := by
  have projected := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.real setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.query_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate)
    work (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native)
  rw [← projected] at supported
  obtain ⟨symbolic, called, same⟩ := mem_support_map_peel _ _ supported
  obtain ⟨receipts, retained, bounded⟩ := program_lift setup checks ambient selected pairs publicKey challenge selectedAccept candidate work native symbolic called
  refine ⟨symbolic.2, receipts, ?_, ?_, bounded⟩
  · have value : result.1 = symbolic.1 := by rw [same]; rfl
    simpa only [value] using retained
  · rw [same]
    rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.query_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.query_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.program_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.program_capacity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.cold_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.cold_atoms

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.program_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.program_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.actual_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.actual_lift

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained
