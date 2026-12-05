-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon
/-! Literal callback compilation preserves the actual absence of Server-token retention. Source native, trusted and writer embeddings derive this absence from their query constructors. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon (Quiet)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev ActualSpec := RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)

def SourceQuiet : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl (.inr (.retain _))) => False
  | _ => True

private theorem simulate_all {J : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy (SourceQuiet (E := E) (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy (SourceQuiet (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (safe query) ih

private theorem word_query_quiet
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (quiet : SourceQuiet query.val) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery query).AllQueriesSatisfy (Quiet (KemSK := KemSK)) := by
  rcases query with ⟨(ambient | (pool | key)) | (root | hmac), allowed⟩
  · cases ambient with
    | inl native => simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Quiet]
    | inr current =>
      cases current <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Quiet]
      case retain accepted => exact False.elim quiet
  · cases pool with
    | create | reveal handle => simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Quiet]
    | decapsulate handle ciphertext => exact False.elim allowed
  · exact False.elim allowed
  · exact False.elim allowed
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Quiet]

private theorem restrict_query
    (query : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (next : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query → OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : (liftM ((ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query) >>= next).AllQueriesSatisfy
      (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict
      (liftM ((ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query query) >>= next) allowed =
      liftM ((RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query
        ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩) >>= fun reply =>
        RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict (next reply)
          (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

/-- The proof-directed literal compiler cannot introduce either excluded Server capability when the actual source tree contains no retain. -/
theorem literal_quiet
    (work : OracleComp (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (KemSK := KemSK)))
    (quiet : work.AllQueriesSatisfy (SourceQuiet (E := E) (KemSK := KemSK))) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed).AllQueriesSatisfy (Quiet (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile, restrict_query,
      simulateQ_bind, simulateQ_spec_query]
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
    exact allQueriesSatisfy_bind (word_query_quiet _ conditions.1)
      (fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) (conditions.2 reply))

/-- Every actual trusted Beacon query excludes Server token retention. Native, KEM and World requests remain otherwise unrestricted. -/
theorem trusted_source_quiet (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld (source := source) (E := E)) work).AllQueriesSatisfy
      (SourceQuiet (E := E) (KemSK := KemSK)) := by
  apply simulate_all
  rintro (world | (other | (pool | key)))
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
    QueryImpl.compose, RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceQuiet]

/-- The complete original native get/body/get/put constructor wrapper also has only the derived literal capabilities. -/
theorem beacon_source_quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalKemInterface.old
        (RegistrationNativeKemBeaconCompiler.beacon work))).AllQueriesSatisfy
          (SourceQuiet (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativeKemBeaconCompiler.beacon, simulateQ_bind]
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativeKemServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      SourceQuiet]
  · intro before
    apply allQueriesSatisfy_bind
    · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
        QueryImpl.simulateQ_compose] using
        trusted_source_quiet ((work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.server.world))
    · intro result
      apply allQueriesSatisfy_bind
      · simp [RegistrationNativeKemServerInterface.get,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          SourceQuiet]
      · intro current
        apply allQueriesSatisfy_bind
        · simp [RegistrationNativeKemServerInterface.put,
            RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
            RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
            SourceQuiet]
        · intro written
          exact allQueriesSatisfy_pure _ _

private theorem generic_query
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source) query)).AllQueriesSatisfy
        (SourceQuiet (E := E) (KemSK := KemSK)) := by
  rcases query with (world | (other | (pool | key))) | writer
  all_goals simp [RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
    RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceQuiet]

private theorem generic_program (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler (source := source)) work)).AllQueriesSatisfy
        (SourceQuiet (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (generic_query query) ih

/-- The complete current Bundle callback, including its actual get/body/get/put and stateful writer, has a source-derived literal certificate. -/
theorem bundle_source_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemBundle.program (n := n) (source := source) (E := E) setup index)).AllQueriesSatisfy
        (SourceQuiet (E := E) (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemBundle.program, simulateQ_bind]
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativeKemServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      SourceQuiet]
  · intro before
    apply allQueriesSatisfy_bind
    · exact generic_program _
    · intro result
      apply allQueriesSatisfy_bind
      · simp [RegistrationNativeKemServerInterface.get,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
          RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
          SourceQuiet]
      · intro current
        apply allQueriesSatisfy_bind
        · simp [RegistrationNativeKemServerInterface.put,
            RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
            RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
            SourceQuiet]
        · intro written
          exact allQueriesSatisfy_pure _ _

/-- Every literal typed callback derives absence of Server retain directly from its actual native constructor, dynamic Bundle, writer or fallback controller. -/
theorem callback_source_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (SourceQuiet (E := E) (KemSK := KemSK)) := by
  cases query with
  | inl coin =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.trusted,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceQuiet]
  | inr command =>
    cases command with
    | accept packet | finish index packet => exact False.elim allowed
    | create edPin mlPin keyId => exact beacon_source_quiet _
    | bundle index => exact bundle_source_quiet setup index
    | _ =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler,
        RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler, RegistrationNativeKemBeaconCompiler.trusted,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
        RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, SourceQuiet, map_eq_bind_pure_comp]


def SourceGetter : (ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- Every actual literal source callback also lacks the original exposed Server getter. The corrected Finish certificate is separate. -/
theorem callback_no_getter (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordTyped.LiteralCallback query) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (fun selected => ¬ SourceGetter (KemSK := KemSK) selected) := by
  apply (RegistrationNativePlatformPublicAdapterArchivalWordTyped.callback_literal setup checks wire query allowed).mono
  intro selected valid
  rcases selected with (ambient | (pool | key)) | (root | hash)
  all_goals simp_all [SourceGetter, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.literal_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.literal_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.trusted_source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.trusted_source_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.beacon_source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.beacon_source_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.bundle_source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.bundle_source_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.callback_source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.callback_source_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.callback_no_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietLiteral.callback_no_getter
