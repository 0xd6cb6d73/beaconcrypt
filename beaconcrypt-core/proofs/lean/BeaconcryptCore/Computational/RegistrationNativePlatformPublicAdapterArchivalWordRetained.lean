-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordReceipts
/-! Executable pending-root/authentication/retention receipts share the same actual provider run. Their erasure is proved locally for arbitrary continuations, then composed with the concrete Current and persistent root-service comparisons. The receipt coordinate is private and adds no native call or live capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State step)
variable {n : Nat} {I KemSK E S Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def implementation (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × State) ProbComp) :=
  fun query before => (fun result => (result.1, (result.2, step query result.1 before.2))) <$> (service query).run before.1

/-- Private receipts keep the exact reply and complete provider/native state for every actual query, without issuing any additional query. -/
theorem query_erase (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S × State) :
    Prod.map id Prod.fst <$> (implementation service query).run before = (service query).run before.1 := by
  simp only [implementation, StateT.run, Functor.map_map, Prod.map_def, id_eq, Prod.mk.eta, id_map']

/-- Receipt erasure keeps the full result and provider poststate of every adaptive word program. -/
theorem program_erase (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × State) :
    Prod.map id Prod.fst <$> (simulateQ (implementation service) work).run before =
      (simulateQ service work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erase service) work before

/-- Each reached receipt update uses the very same underlying query reply and native/provider poststate. -/
theorem query_supported (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S × State)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × (S × State))
    (supported : result ∈ support ((implementation service query).run before)) :
    (result.1, result.2.1) ∈ support ((service query).run before.1) ∧ result.2.2 = step query result.1 before.2 := by
  obtain ⟨actual, reached, same⟩ := mem_support_map_peel _ _ supported
  simpa only [same, Prod.mk.eta, and_true] using reached

/-- A reached successful retain binds the pending original Word descriptor and authenticated packet to that exact accepted agreement and actual returned handle in the same provider transition. -/
theorem retain_supported (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (before : S) (context : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Context)
    (root : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Root)
    (past : List RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Binding)
    (accepted : agreement.ServerAgreement) (handle : Nat) (after : S × State)
    (supported : (.ok (some handle), after) ∈ support ((implementation service (.inl (.inr (.retain accepted)))).run
      (before, ⟨some context, some root, past⟩))) :
    (.ok (some handle), after.1) ∈ support ((service (.inl (.inr (.retain accepted)))).run before) ∧
      after.2 = ⟨some context, none, past ++ [⟨context, root, accepted, handle⟩]⟩ := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordReceipts.retained_recorded] using
    query_supported service (.inl (.inr (.retain accepted))) (before, ⟨some context, some root, past⟩) (.ok (some handle), after) supported

open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {P : Type}

/-- Authenticated pending-root/retention receipts run inside the same concrete typed Accept coupling as its exact native/platform/provider state and actual root trace. -/
theorem typedAccept_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) (receipts : State) :
    Prod.map id (fun result => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate result.1) <$>
      (simulateQ (implementation (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient
        selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient
        selected pairs publicKey challenge candidate)
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.typedAccept_source setup ambient selected pairs publicKey challenge candidate checks packet before]
  simpa only [Functor.map_map, Prod.map_def, id_eq] using
    congrArg (Functor.map (Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)))
      (program_erase (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient
        selected pairs publicKey challenge candidate) (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) (before, receipts))

/-- Every reached actual typed Accept result has a same-run executable receipt extension, with the identical returned token and complete native/provider/root-trace projection. This is source provenance, not an assumed whole-run relation. -/
theorem typedAccept_supported (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) (receipts : State)
    (result : RustM (Option Nat) × RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.ActualState
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient
      selected pairs publicKey challenge candidate)
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before))) :
    ∃ extended, extended ∈ support ((simulateQ (implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate))
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts)) ∧
      result = (extended.1, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate extended.2.1) := by
  rw [← typedAccept_source setup ambient selected pairs publicKey challenge candidate checks packet before receipts] at supported
  exact mem_support_map_peel _ _ supported

/-- The same executable private retention receipts compose with the original persistent real root Book, retaining the actual token, complete ordinary state and original root Read history jointly. -/
theorem typedAccept_book (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) (receipts : State)
    (book : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Book) :
    Prod.map id (fun result => RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
      (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate result.1)) <$>
      (simulateQ (implementation (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient
        selected pairs publicKey challenge candidate))
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, receipts) =
    Prod.map id RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.bookProject <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation
        (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.ordinary setup ambient selected pairs publicKey challenge candidate)
        setup (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
        (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet)).run
      ((RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).1,
        book, (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject
          (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before)).2) := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.typedAccept_word_book setup correct ambient selected pairs publicKey challenge candidate checks packet before book]
  simpa only [Functor.map_map, Prod.map_def, id_eq, Function.comp_def] using
    congrArg (Functor.map (Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceBook.traceProject ∘
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)))
      (program_erase (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient
        selected pairs publicKey challenge candidate) (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) (before, receipts))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.retain_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.retain_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_book' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.typedAccept_book
