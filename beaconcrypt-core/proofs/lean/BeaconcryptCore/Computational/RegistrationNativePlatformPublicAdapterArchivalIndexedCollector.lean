-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCollector
/-! The complete ordinal-indexed source carries the actual callback clock and opening snapshot together with every reached root occurrence. Private collection erases exactly, preserving all low/test/fresh/post behavior and the original persistent source Book. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector
open PqxdhKemIndCca PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector (Base Book Trace project)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec root exposed)
variable {I KemSK E P Value : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
abbrev State := (Base (n := n) (source := source) (P := P) (KemSK := KemSK) × Book) ×
  Trace (n := n) (source := source) (P := P) (KemSK := KemSK)

def enter (query : (Spec (n := n) (source := source)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) : State (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  match query with
  | .inl (_, low) => (before.1, RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.enter low before.1 before.2)
  | _ => before

private theorem enter_project (hmac : HmacSha512)
    (query : (Spec (n := n) (source := source)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    project hmac (enter query before) = project hmac before := by
  rcases query with ⟨ordinal, low⟩ | (get | post) <;> rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat) (candidate : MlKemSharedSecret)

noncomputable def service : QueryImpl (Spec (n := n) (source := source))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query before =>
  (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
      setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))) (root setup checks query)).run (enter query before)

/-- The actual source callback collector projects the same full native/provider state and original root history in either selected or ordinary mode. -/
theorem query_source (correct : SourceRootCorrect setup.source setup.hmac)
    (query : (Spec (n := n) (source := source)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (project setup.hmac) <$> (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run
        (project setup.hmac before) := by
  have same := RegistrationNativePlatformPublicAdapterArchivalWordModeCollector.program setup correct ambient
    selected pairs publicKey challenge candidate (exposed selectedAccept query) (root setup checks query) (enter query before)
  simpa only [service, RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual, StateT.run, enter_project] using same

/-- Complete adaptive ordinal-indexed execution retains all actual timed root occurrences under the same full operational projection. -/
theorem program_source (correct : SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id (project setup.hmac) <$> (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
        (project setup.hmac before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (project setup.hmac)
    (query_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate correct) work before

/-- Erasing only private timed collection leaves the exact same original full source Book execution, without any extra native query. -/
theorem query_erase (query : (Spec (n := n) (source := source)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id Prod.fst <$> (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalIndexedBook.service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before.1 := by
  have erased := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.program_erase
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
      setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) (root setup checks query) (enter query before)
  rcases query with ⟨ordinal, low⟩ | (get | post) <;> exact erased

/-- Private callback clocks and occurrence snapshots erase through the complete arbitrary adaptive source client. -/
theorem program_erase (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id Prod.fst <$> (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedBook.service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_erase setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work before

def cold (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    State (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold native book, ⟨0, none, [], none⟩)

/-- The cold actual collector and private Word trace start from the same literal native/platform sample, with no root/getter/callback history. -/
theorem cold_source (hmac : HmacSha512) (hidden : MlKemSharedSecret)
    (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    project hmac (cold (KemSK := KemSK) native book) =
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project hmac hidden
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK) native) := rfl

def Origins (hmac : HmacSha512) (hidden : MlKemSharedSecret)
    (wordAfter : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (trace : Trace (n := n) (source := source) (P := P) (KemSK := KemSK))
    (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) : Prop :=
  ∀ binding ∈ receipts.retained, ∃ wordRead ∈ wordAfter.2.2,
    wordRead.original = binding.root.original ∧ wordRead.word = binding.root.word ∧
    ∃ entry ∈ trace.roots, RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.read hmac entry =
      some (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead hmac hidden wordRead)

/-- Every supported complete actual timed collector run jointly supplies original Word/token receipts and each retained token's exact source root occurrence, including that occurrence's callback metadata, pre-call state and reply. -/
theorem cold_lift (correct : SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book)
    (result : Value × State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native book))) :
    ∃ (wordAfter : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
      (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State),
      (result.1, (wordAfter, receipts)) ∈ support ((simulateQ
        (RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
          (RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.cold native)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordAfter = project setup.hmac result.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms receipts ≤ 1 ∧
      Origins setup.hmac candidate wordAfter result.2.2 receipts := by
  have projected : (result.1, project setup.hmac result.2) ∈ support
      (Prod.map id (project setup.hmac) <$> (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native book)) := by
    rw [support_map]
    exact Set.mem_image_of_mem (Prod.map id (project setup.hmac)) supported
  rw [program_source setup checks ambient selected pairs publicKey challenge selectedAccept candidate correct,
    cold_source setup.hmac candidate] at projected
  obtain ⟨wordAfter, receipts, retained, same, capacity⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.actual_lift setup checks ambient selected pairs publicKey challenge selectedAccept candidate
      work native (result.1, project setup.hmac result.2) projected
  change RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordAfter = project setup.hmac result.2 at same
  refine ⟨wordAfter, receipts, retained, same, capacity, ?_⟩
  have covered := RegistrationNativePlatformPublicAdapterArchivalIndexedOrigin.cold_covered setup checks ambient selected pairs publicKey challenge selectedAccept candidate
    work native (result.1, (wordAfter, receipts)) retained
  intro binding member
  obtain ⟨wordRead, reached, original, word⟩ := covered.2 binding member
  have actualRead : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead setup.hmac candidate wordRead ∈
      (project setup.hmac result.2).2.2 := by
    rw [← same]
    exact List.mem_map.mpr ⟨wordRead, reached, rfl⟩
  obtain ⟨entry, entryReached, entryRead, _fields⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.occurrence setup.hmac result.2 _ actualRead
  exact ⟨wordRead, reached, original, word, entry, entryReached, entryRead⟩

/-- A retained descriptor names an actual timed collector entry with its original192-byte input, exact pre-call native/provider state and literal reply; all callback and opening metadata remain available on that same entry. -/
theorem retained_occurrence (hmac : HmacSha512) (hidden : MlKemSharedSecret)
    (wordAfter : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (trace : Trace (n := n) (source := source) (P := P) (KemSK := KemSK))
    (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State)
    (origins : Origins hmac hidden wordAfter trace receipts)
    (binding : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding) (member : binding ∈ receipts.retained) :
    ∃ entry ∈ trace.roots, entry.request = RegistrationNativePlatformPublicAdapterArchivalWordRootKey.request binding.root.original binding.root.word hidden ∧
      ∃ wordRead ∈ wordAfter.2.2, wordRead.original = binding.root.original ∧ wordRead.word = binding.root.word ∧
        RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.project hidden wordRead.before = entry.before.1 ∧
        wordRead.reply = entry.reply := by
  obtain ⟨wordRead, reached, original, word, entry, entryReached, entryRead⟩ := origins binding member
  have fields := RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCollector.read_fields hmac entry _ entryRead
  refine ⟨entry, entryReached, ?_, wordRead, reached, original, word, fields.1, fields.2.2⟩
  exact fields.2.1.symm.trans (by simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.evaluateRead, original, word])

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.cold_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.cold_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.cold_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.retained_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector.retained_occurrence

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCollector
