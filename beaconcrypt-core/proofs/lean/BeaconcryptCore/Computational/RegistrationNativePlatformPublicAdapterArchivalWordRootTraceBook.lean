-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent
/-! Exact root-service read histories are coupled to the private provider trace for arbitrary earlier Book/cache contents. The joint comparison retains each original request, actual Extract/Expand receipt, native/provider state and complete callback reply; it does not identify receipts merely by equal output roots. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook
open PqxdhKemIndCca
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalRootService (Read Fixed)
variable {I KemSK E S Value : Type} {base : OracleSpec I} {n : Nat} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Old := RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)

def readStep (hmac : HmacSha512) (request : agreement.RootKdfRequest) (past : List Read) : List Read :=
  if Fixed request then
    let prk := extract hmac (absBytes request.input)
    past ++ [⟨request, prk, expandRoot hmac prk⟩]
  else past

noncomputable def reader (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ordinary : QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × List Read) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, before.2))) <$> (ordinary query).run before.1
  | .inr (.inl request) => fun before => pure (.Some (RegistrationAgreementShared.rootResponse setup.source.crypto request),
      (before.1, readStep setup.hmac request before.2))
  | .inr (.inr query) => pure (setup.hmac.eval query.1 query.2)

/-- Public real HMAC preserves every earlier root receipt even when it updates the private shared cache and touch history. -/
theorem public_reads (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id Prod.snd <$> (RegistrationNativePlatformPublicAdapterArchivalRootService.publicHmac hmac
      (PqxdhJointDhExtractFamily.actualExtract hmac) key message).run before = pure (hmac.eval key message, before.2) := by
  have same := congrArg (Functor.map (fun reply => (reply, before.2)))
    (RegistrationNativePlatformPublicAdapterArchivalRootService.public_real hmac key message before)
  simpa only [RegistrationNativePlatformPublicAdapterArchivalRootService.publicHmac, StateT.run,
    Functor.map_map, Prod.map_def, id_eq, map_pure] using same

def bookProject (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) : S × List Read :=
  (before.1, before.2.2)

/-- Erasing only cache/touch bookkeeping retains the actual source reply, full ordinary poststate and exact accumulated root Read list on every callback. -/
theorem book_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ordinary : QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id bookProject <$> (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation ordinary setup
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac) query).run before =
      (reader setup ordinary query).run (bookProject before) := by
  rcases query with query | (request | publicQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, reader,
      bookProject, StateT.run, Functor.map_map, Prod.map_def, id_eq]
  · by_cases fixed : Fixed request
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run]
      have same := RegistrationNativePlatformPublicAdapterArchivalRootService.real_fixed setup.source setup.hmac request fixed before.2
      simp only [StateT.run] at same
      rw [same]
      simp only [reader, readStep, fixed, ite_true, bookProject, Prod.map_def, id_eq, map_pure,
        RegistrationNativePlatformPublicAdapterArchivalRootService.root_source setup.source setup.hmac correct request fixed]
    · simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, reader,
        RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter, StateT.run, fixed, ite_false,
        bookProject, readStep, Prod.map_def, id_eq, map_pure]
  · have same := congrArg (Functor.map (fun result => (result.1, (before.1, result.2))))
      (public_reads setup.hmac publicQuery.1 publicQuery.2 before.2)
    simpa only [RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, reader, StateT.run,
      Functor.map_map, bookProject, Prod.map_def, id_eq, map_pure, StateT.monad_pure_def, StateT.pure] using same

/-- The same joint Read history law holds for any adaptive full source continuation and arbitrary incoming private Book/cache. -/
theorem book_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ordinary : QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : S × RegistrationNativePlatformPublicAdapterArchivalRootService.State) :
    Prod.map id bookProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation ordinary setup
      (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) work).run before =
      (simulateQ (reader setup ordinary) work).run (bookProject before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ bookProject (book_query setup correct ordinary) work before

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {P : Type}

noncomputable def ordinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) :
    QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState
        (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) ProbComp) :=
  fun query => RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual setup ambient selected pairs publicKey challenge candidate (.inl query)

def traceProject (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
    (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK) × List Read :=
  ((before.1, before.2.1), before.2.2.map RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualRead.read)

/-- The provider trace projects to the same original source requests and Read history as the persistent root service, retaining the complete native/platform/provider poststate. -/
theorem trace_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id traceProject <$> (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient
      selected pairs publicKey challenge candidate query).run before =
      (reader setup (ordinary setup ambient selected pairs publicKey challenge candidate) query).run (traceProject before) := by
  rcases before with ⟨native, early, past⟩
  rcases query with (ambientQuery | kemQuery) | (request | publicQuery)
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.liftAmbient,
      ordinary, reader, traceProject, StateT.run, Functor.map_map, Prod.map_def, id_eq]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.actual, ordinary, reader,
      traceProject, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta]
    rfl
  · by_cases fixed : Fixed request
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.actualTrace, reader, traceProject,
      readStep, fixed, ite_true, ite_false, StateT.run, Prod.map_def, id_eq,
      StateT.monad_pure_def, StateT.pure, map_pure, List.map_append, List.map_cons, List.map_nil]
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual, reader, traceProject,
      StateT.run, StateT.monad_pure_def, StateT.pure, Prod.map_def, id_eq, map_pure]

/-- Every adaptive source continuation retains the complete native/provider state and the same ordered original root receipts after trace projection. -/
theorem trace_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id traceProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient
      selected pairs publicKey challenge candidate) work).run before =
      (simulateQ (reader setup (ordinary setup ambient selected pairs publicKey challenge candidate)) work).run (traceProject before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ traceProject
    (trace_query setup ambient selected pairs publicKey challenge candidate) work before

/-- The concrete provider trace and persistent real root Book agree jointly on the actual typed Accept reply, full native/provider poststate and original root Read history, for any incoming cache. -/
theorem typedAccept_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id traceProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient
      selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run before =
    Prod.map id bookProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
      (ordinary setup ambient selected pairs publicKey challenge candidate) setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      ((traceProject before).1, book, (traceProject before).2) := by
  rw [trace_program, book_program setup correct]
  rfl

/-- The executable word callback and the original real root-service Book have the same token/native/provider/Read-history marginal. Only the private cache/touch fields are forgotten; all original pre-clear inputs remain in the Read history. -/
theorem typedAccept_word_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id (traceProject ∘ RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
    Prod.map id bookProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
      (ordinary setup ambient selected pairs publicKey challenge candidate) setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      ((traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).1,
        book, (traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).2) := by
  rw [← typedAccept_book setup correct ambient selected pairs publicKey challenge candidate checks packet]
  simpa only [Functor.map_map, Prod.map_def, id_eq, Function.comp_def] using
    congrArg (Functor.map (Prod.map id traceProject))
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.typedAccept_source setup ambient selected pairs publicKey challenge candidate checks packet before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.public_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.public_reads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.book_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.book_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.book_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.book_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.typedAccept_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.typedAccept_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.typedAccept_word_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.typedAccept_word_book
