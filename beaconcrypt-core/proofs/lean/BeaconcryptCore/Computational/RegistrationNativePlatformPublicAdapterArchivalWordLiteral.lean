-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient
/-! Literal source continuations retain every native/Current operation, generated key creation/reveal and public HMAC query. Shared-secret getters and honest root requests are excluded by a proof-directed restriction, with no replacement reply on impossible branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def Literal : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr (.inl .create)) => True
  | .inl (.inr (.inl (.reveal _))) => True
  | .inl (.inr (.inl (.decapsulate _ _))) => False
  | .inl (.inr (.inr _)) => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True

abbrev Spec : OracleSpec {query : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain // Literal query} :=
  fun query => (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query.val

def sourceQuery : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query.val

def wordQuery : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | ⟨.inl (.inl query), _⟩ => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)
  | ⟨.inl (.inr (.inl .create)), _⟩ => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl .create)))))
  | ⟨.inl (.inr (.inl (.reveal handle))), _⟩ => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))
  | ⟨.inl (.inr (.inl (.decapsulate _ _))), allowed⟩ => False.elim allowed
  | ⟨.inl (.inr (.inr _)), allowed⟩ => False.elim allowed
  | ⟨.inr (.inl _), allowed⟩ => False.elim allowed
  | ⟨.inr (.inr query), _⟩ => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr query))

noncomputable def restrict : (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) →
    work.AllQueriesSatisfy (Literal (KemSK := KemSK)) → OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value
  | .pure value, _ => pure value
  | .queryBind query next, allowed => liftM ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
      ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩) >>= fun reply =>
      restrict (next reply) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)

private theorem restrict_query (query : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (next : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query → OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : (liftM ((ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query) >>= next).AllQueriesSatisfy (Literal (KemSK := KemSK))) :
    restrict (liftM ((ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query) >>= next) allowed =
      liftM ((Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩) >>= fun reply =>
        restrict (next reply) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

/-- The literal compiler exactly retains the entire source AST on every possible reply. -/
theorem restrict_source (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (Literal (KemSK := KemSK))) :
    simulateQ sourceQuery (restrict work allowed) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [restrict_query, simulateQ_bind, simulateQ_spec_query, sourceQuery]
    exact bind_congr fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)

open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {I P : Type} {base : OracleSpec I}

/-- Every permitted literal query preserves the actual reply and complete native/platform/provider/root-trace state. -/
theorem query (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (request : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (wordQuery request)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        (sourceQuery request)).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  rcases request with ⟨(ambientQuery | (poolQuery | key)) | (rootRequest | hmacRequest), allowed⟩
  · simpa only [wordQuery, sourceQuery, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordAmbient.sourceAmbient] using
      RegistrationNativePlatformPublicAdapterArchivalWordAmbient.query setup ambient selected pairs publicKey challenge candidate ambientQuery before
  · cases poolQuery with
    | create =>
      have same := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source setup
        (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
        selected pairs publicKey challenge candidate (.inl (.inr (.inl .create))) before
      simp only [wordQuery, sourceQuery, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
        Prod.map_def, id_eq]
      convert same using 1 <;> rfl
    | reveal handle =>
      have same := RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.query_source setup
        (RegistrationNativePlatformPublicAdapterArchivalWordCurrentProvider.other ambient)
        selected pairs publicKey challenge candidate (.inl (.inr (.inl (.reveal handle)))) before
      simp only [wordQuery, sourceQuery, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
        RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.configuration,
        Prod.map_def, id_eq]
      convert same using 1 <;> rfl
    | decapsulate handle ciphertext => exact False.elim allowed
  · exact False.elim allowed
  · exact False.elim allowed
  · simp only [wordQuery, sourceQuery, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.actual,
      StateT.run_pure, map_pure, Prod.map_def, id_eq]

noncomputable def compile
    (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (Literal (KemSK := KemSK))) :
    OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value :=
  simulateQ wordQuery (restrict work allowed)

/-- Any proved literal source continuation retains its whole actual operational execution under Word projection. -/
theorem program_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (Literal (KemSK := KemSK)))
    (before : RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
      (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)) :
    Prod.map id (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate)
        (compile work allowed)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate)
        work).run (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate before) := by
  have same := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.symbolic setup ambient selected pairs publicKey challenge candidate ∘ₛ wordQuery)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTraceCurrent.actual setup ambient selected pairs publicKey challenge candidate ∘ₛ sourceQuery)
    (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate)
    (query setup ambient selected pairs publicKey challenge candidate) (restrict work allowed) before
  simpa only [compile, QueryImpl.simulateQ_compose, restrict_source] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral.program_source
