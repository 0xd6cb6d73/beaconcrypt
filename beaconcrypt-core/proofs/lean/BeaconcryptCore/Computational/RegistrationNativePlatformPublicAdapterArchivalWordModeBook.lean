-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeEarly
/-! Selected and ordinary callback modes retain the same original pre-clear root request/Read history in the real persistent source Book. Only private cache/touch and trace bookkeeping are projected; the actual native/provider state and complete callback reply are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook
open PqxdhKemIndCca
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook (Spec Old reader traceProject bookProject)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

noncomputable def ordinary (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) :
    QueryImpl (Old (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.ActualState
        (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) ProbComp) := fun query =>
  RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.plain setup ambient selected pairs publicKey challenge candidate exposed (.inl query)

/-- Both actual callback modes preserve complete native/provider state and the exact original root Read list under source-Book projection. -/
theorem trace_query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id traceProject <$> (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient
      selected pairs publicKey challenge candidate exposed query).run before =
      (reader setup (ordinary setup ambient selected pairs publicKey challenge candidate exposed) query).run (traceProject before) := by
  rcases query with (ambientQuery | (poolQuery | key)) | (request | publicQuery)
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query setup ambient selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query setup ambient selected pairs publicKey challenge candidate _ before
  · cases exposed with
    | true => exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query setup ambient selected pairs publicKey challenge candidate _ before
    | false =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
        RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.actual, ordinary,
        RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.plain, reader, traceProject,
        Bool.false_eq_true, ite_false, StateT.lift, StateT.run, bind_pure_comp, Functor.map_map]
      rfl
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query setup ambient selected pairs publicKey challenge candidate _ before
  · exact RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.trace_query setup ambient selected pairs publicKey challenge candidate _ before

/-- Every adaptive source continuation retains the complete native/provider state and the same ordered original root receipts after trace projection. -/
theorem trace_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id traceProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient
      selected pairs publicKey challenge candidate exposed) work).run before =
      (simulateQ (reader setup (ordinary setup ambient selected pairs publicKey challenge candidate exposed)) work).run (traceProject before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ traceProject
    (trace_query setup ambient selected pairs publicKey challenge candidate exposed) work before



/-- The actual root Book and private root trace have the same complete source execution and ordered original Read list for every adaptive program and arbitrary incoming cache/touch history. -/
theorem program_book (setup : PqxdhServerAuthExperiment.Setup base KemSK) (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id traceProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.actual setup ambient
      selected pairs publicKey challenge candidate exposed) work).run before =
      Prod.map id bookProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (ordinary setup ambient selected pairs publicKey challenge candidate exposed) setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac)) work).run
          ((traceProject before).1, book, (traceProject before).2) := by
  rw [trace_program, RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.book_program setup correct]
  rfl

/-- The executable word callback and the original real root-service Book have the same token/native/provider/Read-history marginal. Only the private cache/touch fields are forgotten; all original pre-clear inputs remain in the Read history. -/
theorem typedAccept_word_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id (traceProject ∘ RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before =
    Prod.map id bookProject <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
      (ordinary setup ambient selected pairs publicKey challenge candidate exposed) setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      ((traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).1,
        book, (traceProject (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).2) := by
  rw [← program_book setup correct ambient selected pairs publicKey challenge candidate exposed (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)]
  simpa only [Functor.map_map, Prod.map_def, id_eq, Function.comp_def] using
    congrArg (Functor.map (Prod.map id traceProject))
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.typedAccept_source setup ambient selected pairs publicKey challenge candidate exposed checks packet before)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.trace_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.trace_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.trace_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.trace_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.program_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.program_book

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.typedAccept_word_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook.typedAccept_word_book

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeBook
