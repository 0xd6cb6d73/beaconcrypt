-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax
/-! Proof-directed literal compilation retains bind and query structure. Its field frame below admits only the source's known-install World effects, native primitives and pool/Current services. Complete native owner wrappers are handled separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral
open RegistrationNativePlatformPublicAdapterArchivalWordLiteral (ActualSpec WordSpec Literal compile restrict)
variable {n : Nat} {KemSK E A B : Type} {source : RegistrationNativeMldsa.Source}
local notation "Lit" => Literal (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Safe" => RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax.Allowed (n := n) (source := source) (E := E) (KemSK := KemSK)

theorem compile_bind (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (next : A → OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) B)
    (first : AllQueriesSatisfy work Lit) (later : ∀ value, AllQueriesSatisfy (next value) Lit) :
    compile (work >>= next) (allQueriesSatisfy_bind first later) =
      compile work first >>= fun value => compile (next value) (later value) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query tail ih =>
    change (do
      let reply ← RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery
        ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1⟩
      compile (tail reply >>= next) _) = _
    rw [show compile (liftM ((ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query) >>= tail) first =
      (do
        let reply ← RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery
          ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1⟩
        compile (tail reply) _) from rfl]
    rw [bind_assoc]
    exact bind_congr fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp first).2 reply)

theorem compile_query (query : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (allowed : Lit query) :
    compile (liftM ((ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query))
      ((allQueriesSatisfy_query_iff _ _).mpr allowed) = RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery ⟨query,allowed⟩ := by
  change (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery ⟨query,allowed⟩ >>= pure) = _
  exact bind_pure _

/-- Equality of literal source ASTs transports their internally supplied query certificate. -/
theorem compile_congr {left right : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) A}
    (same : left = right) (first : AllQueriesSatisfy left Lit) (second : AllQueriesSatisfy right Lit) :
    compile left first = compile right second := by
  cases same
  rfl

def Allowed : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl (.inl (.world (.inr capability)))) => ¬RegistrationNativeSeedDelayFrames.ReadsSeed capability
  | .inl (.inl (.inl (.world (.inl _)))) => True
  | .inl (.inl (.inl (.primitive _))) => True
  | .inl (.inl (.inl _)) => False
  | .inr (.inl _) => False
  | _ => True

private theorem query_safe (query : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (literal : Lit query) (allowed : Allowed (KemSK := KemSK) query) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery ⟨query,literal⟩) Safe := by
  rcases query with ((nativeQuery | currentQuery) | (poolQuery | key)) | (request | hmacQuery)
  · cases nativeQuery with
    | world query =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, allQueriesSatisfy_query_iff]
      cases query <;> exact allowed
    | primitive query =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, allQueriesSatisfy_query_iff]
      trivial
    | _ => exact False.elim allowed
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, allQueriesSatisfy_query_iff]
    trivial
  · cases poolQuery with
    | create | reveal handle =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, allQueriesSatisfy_query_iff]
      trivial
    | decapsulate handle ciphertext => exact False.elim literal
  · exact False.elim literal
  · exact False.elim literal
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, allQueriesSatisfy_query_iff]
    trivial

/-- The literal restriction preserves the source's known-only effect certificate; no root reply condition is involved. -/
theorem compile_safe (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (literal : AllQueriesSatisfy work Lit) (allowed : AllQueriesSatisfy work (Allowed (KemSK := KemSK))) :
    AllQueriesSatisfy (compile work literal) Safe := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    change AllQueriesSatisfy (do
      let reply ← RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery
        ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp literal).1⟩
      compile (next reply) _) Safe
    exact allQueriesSatisfy_bind
      (query_safe query ((allQueriesSatisfy_query_bind_iff _ _ _).mp literal).1 ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)
      (fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp literal).2 reply)
        (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply))

/-- Every source ambient query is retained by the literal restriction, including exact native get and put. -/
theorem ambient_literal (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient
    (n := n) (source := source) (E := E)) A) :
    AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK)) work) Lit := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.sourceAmbient]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) ih

/-- Literal compilation preserves the complete native ambient program as an AST, including its original reads and state replacements. -/
theorem compile_ambient (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient
    (n := n) (source := source) (E := E)) A)
    (literal : AllQueriesSatisfy (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK)) work) Lit) :
    compile (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK)) work) literal =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (n := n) (source := source) (E := E) (KemSK := KemSK)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    change (do
      let reply ← (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (n := n) (source := source) (E := E) (KemSK := KemSK)) query
      compile (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.sourceAmbient (n := n) (source := source) (E := E) (KemSK := KemSK)) (next reply)) _) = _
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun reply => ih reply _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.ambient_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.ambient_literal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectLiteral.compile_ambient
