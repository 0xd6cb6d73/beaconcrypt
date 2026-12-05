-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRetained
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook
/-! The complete ordinal-indexed current source and its private Word trace preserve the exact same real root Book Read history and full operational native/provider state. Ordered original requests, rather than equal returned root values, align the histories. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook
open PqxdhKemIndCca
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec root exposed)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook (traceProject bookProject)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev ActualBase := RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev ActualTrace := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
abbrev State := ActualBase (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State
abbrev Common := ActualBase (n := n) (source := source) (P := P) (KemSK := KemSK) × List RegistrationNativePlatformPublicAdapterArchivalRootService.Read
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat) (candidate : MlKemSharedSecret)

noncomputable def service : QueryImpl (Spec (n := n) (source := source))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
    (RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query))
    setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) (root setup checks query)

noncomputable def reader : QueryImpl (Spec (n := n) (source := source))
    (StateT (Common (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.reader setup
    (RegistrationNativePlatformPublicAdapterArchivalWordModeBook.ordinary setup ambient selected pairs publicKey challenge candidate (exposed selectedAccept query)))
    (root setup checks query)

/-- Actual ordinal-indexed operations retain their complete operational state and ordered original Read history under private trace projection. -/
theorem query_trace (query : (Spec (n := n) (source := source)).Domain)
    (before : ActualTrace (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id traceProject <$>
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (reader setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (traceProject before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeBook.trace_program setup ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (root setup checks query) before

/-- Every actual real Book update has exactly the same source reply, full operational poststate and original Read list; only private cache/touch bookkeeping is erased. -/
theorem query_book (correct : SourceRootCorrect setup.source setup.hmac) (query : (Spec (n := n) (source := source)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id bookProject <$> (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run before =
      (reader setup checks ambient selected pairs publicKey challenge selectedAccept candidate query).run (bookProject before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.book_program setup correct _ (root setup checks query) before

/-- Complete adaptive indexed execution aligns the exact original root Read sequence and operational state for any earlier private cache/touch contents. -/
theorem program_book (correct : SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : ActualTrace (n := n) (source := source) (P := P) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id traceProject <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run before =
      Prod.map id bookProject <$>
        (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
          ((traceProject before).1, book, (traceProject before).2) := by
  have traced := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ traceProject
    (query_trace setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work before
  have booked := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ bookProject
    (query_book setup checks ambient selected pairs publicKey challenge selectedAccept candidate correct) work
      ((traceProject before).1, book, (traceProject before).2)
  exact traced.trans booked.symm


def cold (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) : State (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  ((native, (PqxdhLiveKemBirth.empty, none)), book, [])

/-- Cold source Book initialization uses the same exact native/platform sample, empty pool/getter and empty original Read history, independently of the hidden candidate. -/
theorem cold_source (hmac : HmacSha512) (hidden : MlKemSharedSecret)
    (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    ((traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project hmac hidden
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK) native))).1, book,
      (traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project hmac hidden
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK) native))).2) = cold (KemSK := KemSK) native book := rfl

/-- Every supported full source Book result has the same actual operational native/provider poststate and ordered original Read history in a joint Word/token receipt execution with globally at most one Server atom origin. -/
theorem cold_lift (correct : SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book)
    (result : Value × State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native book))) :
    ∃ (wordAfter : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState (n := n) (source := source) (P := P) (KemSK := KemSK))
      (receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State),
      (result.1, (wordAfter, receipts)) ∈ support
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run
          (RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.cold native)) ∧
      traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate wordAfter) = bookProject result.2 ∧
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms receipts ≤ 1 := by
  have projected : (result.1, bookProject result.2) ∈ support
      (Prod.map id bookProject <$> (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept candidate) work).run (cold native book)) := by
    rw [support_map]
    exact Set.mem_image_of_mem (Prod.map id bookProject) supported
  have sameRun := program_book setup checks ambient selected pairs publicKey challenge selectedAccept candidate correct work
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK) native)) book
  rw [cold_source] at sameRun
  rw [← sameRun] at projected
  obtain ⟨actual, called, same⟩ := mem_support_map_peel _ _ projected
  obtain ⟨wordAfter, receipts, retained, operation, bounded⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalIndexedRetained.actual_lift setup checks ambient selected pairs publicKey challenge selectedAccept candidate work native actual called
  refine ⟨wordAfter, receipts, ?_, ?_, bounded⟩
  · have value : result.1 = actual.1 := congrArg Prod.fst same
    simpa only [value] using retained
  · rw [operation]
    exact (congrArg Prod.snd same).symm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.query_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.query_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.query_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.query_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.program_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.program_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook.cold_lift

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedBook
