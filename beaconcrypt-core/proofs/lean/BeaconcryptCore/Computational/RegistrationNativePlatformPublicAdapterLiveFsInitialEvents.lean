-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsCompletion
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution

/-! The actual initial-payload live-read event combines the original pre-Build J with its deterministic KEM-partnered source witness and exact initial-key freshness. Terminal failures retain the event and use the original false guess default. The completion boundary and global challenged-Beacon sequence-one receiver exclusion are operational facts on the actual source; application plaintext has no read address. Original public/challenge attempts keep their resource classes, including refused challenges, and reads retain their separate cap. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
open BeaconcryptCore.Refinement

variable {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}

/-- The exact public initial-payload challenge interface with narrow live reads appended. -/
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

/-- Every public query, including a rejected challenge, keeps its original resource class. -/
def publicKind (kind : Fin 14) : (Spec (source := source) (KemSK := KemSK)).Domain → Bool
  | .inl query => decide (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass query = kind)
  | .inr _ => false

/-- The original public budgets together with a separate cap on all live-read attempts. -/
def LiveRespects (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) Value) : Prop :=
  (∀ kind, work.IsQueryBoundP (fun query => publicKind (source := source) (KemSK := KemSK) kind query = true) (budget.cap kind)) ∧
    work.IsQueryBoundP (fun query => query.isRight = true) qRead

/-- An initial-payload client can use its original public interface without live reads. -/
def embed : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec
    (OracleComp (Spec (source := source) (KemSK := KemSK))) :=
  fun query => (Spec (source := source) (KemSK := KemSK)).query (.inl query)

private theorem never_bound {ι α : Type} {spec : OracleSpec ι} (oa : OracleComp spec α) (n : Nat) :
    oa.IsQueryBoundP (fun _ => False) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => trivial
  | query_bind query continuation ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl not_false, fun reply => ih reply _⟩

/-- No-read embedding preserves the complete original public resource premise. -/
theorem embed_respects (budget : PqxdhDeploymentInterface.Budget)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec Value)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work) :
    LiveRespects (source := source) (KemSK := KemSK) budget 0
      (simulateQ (embed (source := source) (KemSK := KemSK)) work) := by
  constructor
  · intro kind
    apply RawCtxSourceOpen.simulate_bound _
      (fun query => RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass query = kind) _ work _ (bounded kind)
    intro query
    rw [embed, isQueryBoundP_query_iff]
    intro counted
    simp only [publicKind, decide_eq_true_eq] at counted
    simp [counted]
  · apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0
    · exact never_bound work 0
    · intro query
      rw [embed, isQueryBoundP_query_iff]
      simp

#guard_full_output_values eligible includes [
  RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness,
  RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode,
  RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible]
#guard_full_output_values eligibleCorrect includes [eligible,
  RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.correct,
  RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.finalGuess]
#guard_full_output_values completion_boundary includes [completion_boundary_fields,
  RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token, closed_fields]
#guard_full_output_values challenge_J_preserved includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.challenge_admitted]
#guard_full_output_values no_seq1_skipped includes [
  RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_receiver_safe,
  RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.initialized_clock_zero,
  RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.finish_success_consumed,
  RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.consumed_no_seq1]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Spec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.publicKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms publicKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LiveRespects
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms embed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.embed_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms embed_respects
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
