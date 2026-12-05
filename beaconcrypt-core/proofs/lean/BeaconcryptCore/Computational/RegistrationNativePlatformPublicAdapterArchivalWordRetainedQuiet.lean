-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral
/-! Every complete actual typed callback outside Accept lacks both Server-token retention and the exposed Server getter. This all-reply source certificate includes native creation, dynamic Bundle writing, corrected Finish and every failure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon (Quiet)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral (literal_quiet callback_source_quiet)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape (Retains)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def NonAccept : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.accept _) => False
  | _ => True

def Getter : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl (.inl (.inr (.inr _)))) => True
  | _ => False

instance : DecidablePred (Getter (n := n) (source := source) (E := E) (KemSK := KemSK)) := fun query => by
  rcases query with ambient | (((other | (pool | key)) | root) | hash)
  all_goals dsimp only [Getter]; infer_instance

/-- Every actual non-Accept Word callback has a combined source-tree certificate, derived internally for the literal constructor/Bundle/native callbacks and full corrected Beacon Finish. -/
theorem query_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : NonAccept query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  cases query with
  | inl coin => exact literal_quiet _ _ (callback_source_quiet setup checks wire (.inl coin) trivial)
  | inr command =>
    cases command with
    | accept packet => exact False.elim allowed
    | finish index packet =>
      exact RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.beacon_quiet
        setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
    | _ => exact literal_quiet _ _ (callback_source_quiet setup checks wire _ trivial)

private theorem quiet_no_retain
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (quiet : Quiet query) :
    ¬ Retains (KemSK := KemSK) query := by
  cases query with
  | inl ambient =>
    cases ambient with
    | inl native => simp only [Retains, not_false_eq_true]
    | inr current => cases current <;> simp_all [Quiet, Retains]
  | inr kernel => simp only [Retains, not_false_eq_true]

private theorem quiet_no_getter
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (quiet : Quiet query) :
    ¬ Getter (KemSK := KemSK) query := by
  rcases query with ambient | (((other | (pool | key)) | root) | hash)
  all_goals simp_all [Quiet, Getter]

/-- The actual callback tree spends zero Server-retain queries, including every refused/failed/divergent branch. -/
theorem query_no_retain (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : NonAccept query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (Retains (KemSK := KemSK)) 0 := by
  simpa only [not_not] using (isQueryBoundP_zero_iff _ (fun query => ¬ Retains (n := n) (source := source) (E := E) (KemSK := KemSK) query)).2
    ((query_quiet setup checks wire query allowed).mono quiet_no_retain)

/-- The actual callback tree spends zero exposed encapsulation getter queries; indexed candidate routing may therefore change that getter without changing any non-Accept callback. -/
theorem query_no_getter (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : NonAccept query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (Getter (KemSK := KemSK)) 0 := by
  simpa only [not_not] using (isQueryBoundP_zero_iff _ (fun query => ¬ Getter (n := n) (source := source) (E := E) (KemSK := KemSK) query)).2
    ((query_quiet setup checks wire query allowed).mono quiet_no_getter)


/-- Replacing only the exposed getter leaves every complete actual non-Accept callback unchanged. The proof uses the callback's source-derived query certificate. -/
theorem query_substitution {m : Type → Type} [Monad m] [LawfulMonad m]
    (left right : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) m)
    (agree : ∀ query, ¬ Getter (KemSK := KemSK) query → left query = right query)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : NonAccept query) :
    simulateQ left (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query) =
      simulateQ right (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks wire query) := by
  have certificate := (query_quiet (n := n) (source := source) (E := E) setup checks wire query allowed).mono quiet_no_getter
  generalize workEq : RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query = work at certificate ⊢
  clear workEq
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure]
  | query_bind selected next ih =>
    have safe := (allQueriesSatisfy_query_bind_iff _ _ _).mp certificate
    simp only [simulateQ_bind, simulateQ_spec_query, agree selected safe.1]
    exact bind_congr (fun reply => ih reply (safe.2 reply))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_no_getter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.query_substitution
