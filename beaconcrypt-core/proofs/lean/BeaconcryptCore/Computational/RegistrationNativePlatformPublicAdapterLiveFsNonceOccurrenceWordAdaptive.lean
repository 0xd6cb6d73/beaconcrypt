-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceWordAllowance

/-! All actual Word calls share one entering lifetime allowance. The low leaf enters its original typed program, while view/read/KEM leaves spend zero and retain their actual reached invariant and allowance. The adaptive induction passes the SAME supported reply, Word and allocation counter to the continuation; terminal pure then supplies the whole-program cap internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A B : Type} {base : OracleSpec I}
variable {budget : PqxdhDeploymentInterface.Budget}
variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem word_other_continuation_bound
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (other : wordOther (source := source) (KemSK := KemSK) query)
    (next : (((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
      State n source P KemSK) × Nat) → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B)
    (before : State n source P KemSK) (counter : Nat) (held : LifetimeInvariant rootIndex before)
    (later : ∀ actual, actual ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((Component.wordQueries cfg rootIndex target query).run before))).run counter) →
      LifetimeInvariant rootIndex actual.1.2 → (next actual).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected actual.1.2)) :
    (((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.wordQueries cfg rootIndex target query).run before))).run counter) >>= next).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before) := by
  have bounded := compiled_word_other_selected_zero cfg rootIndex target world stop direction ordinal query other before counter
  have composed := isQueryBoundP_bind bounded (m := lifetimeAllowance direction ordinal cfg.selected before)
    (fun actual supported => by
      have original := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter actual supported
      have middleHeld := word_query_lifetime_invariant cfg rootIndex target query before held actual.1 original
      have tail := later actual supported middleHeld
      have paid := compiled_word_other_lifetime_payment cfg rootIndex target world stop direction ordinal query other before counter actual supported
      exact tail.mono paid)
  simpa only [Nat.zero_add] using composed

/-- One actual Word query and its SAME reached continuation use one entering allowance; all callback obligations are internal. -/
theorem compiled_word_query_continuation_bound
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (next : (((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query ×
      State n source P KemSK) × Nat) → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B)
    (before : State n source P KemSK) (counter : Nat) (held : LifetimeInvariant rootIndex before)
    (later : ∀ actual, actual ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((Component.wordQueries cfg rootIndex target query).run before))).run counter) →
      LifetimeInvariant rootIndex actual.1.2 → (next actual).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected actual.1.2)) :
    (((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.wordQueries cfg rootIndex target query).run before))).run counter) >>= next).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before) := by
  cases query with
  | low parsed query =>
    exact compiled_low_continuation_bound cfg rootIndex world stop direction ordinal parsed query next before counter held later
  | view => exact word_other_continuation_bound cfg rootIndex target world stop direction ordinal .view trivial next before counter held later
  | read transcript request =>
    exact word_other_continuation_bound cfg rootIndex target world stop direction ordinal (.read transcript request) trivial next before counter held later
  | kem handle => exact word_other_continuation_bound cfg rootIndex target world stop direction ordinal (.kem handle) trivial next before counter held later

/-- Arbitrary adaptive Word syntax passes actual replies and remaining potential forward without a fresh budget per query. -/
theorem compiled_word_continuation_bound
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (next : ((A × State n source P KemSK) × Nat) → OracleComp AdaptiveCtxDynamicKnownKeys.Spec B)
    (before : State n source P KemSK) (counter : Nat) (held : LifetimeInvariant rootIndex before)
    (later : ∀ actual, actual ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before))).run counter) →
      LifetimeInvariant rootIndex actual.1.2 → (next actual).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected actual.1.2)) :
    (((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before))).run counter) >>= next).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before) := by
  induction work using OracleComp.inductionOn generalizing before counter with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind] at *
    exact later ((value, before), counter) (by simp only [support_pure, Set.mem_singleton_iff]) held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    apply compiled_word_query_continuation_bound cfg rootIndex target world stop direction ordinal query _ before counter held
    intro actual queried middleHeld
    apply ih actual.1.1 actual.1.2 actual.2 middleHeld
    intro result continued finalHeld
    apply later result ?_ finalHeld
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact (mem_support_bind_iff _ _ _).mpr ⟨actual, queried, continued⟩

/-- The complete actual adaptive Word program has one total selected sealing cap, paid by its entering shared lifetime potential. -/
theorem compiled_word_program_lifetime_bound
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (counter : Nat) (held : LifetimeInvariant rootIndex before) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((simulateQ (Component.wordQueries cfg rootIndex target) work).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (lifetimeAllowance direction ordinal cfg.selected before) := by
  have bounded := compiled_word_continuation_bound cfg rootIndex target world stop direction ordinal work pure before counter held
    (fun _ _ _ => isQueryBoundP_pure _ _ _)
  simpa only [bind_pure] using bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_query_continuation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_query_continuation_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_query_continuation_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_low_continuation_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_selected_zero, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_other_lifetime_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.word_query_lifetime_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_continuation_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_continuation_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_continuation_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_query_continuation_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_program_lifetime_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_program_lifetime_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_program_lifetime_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_word_continuation_bound]
