-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
/-! The selected pool handle is refused before any query. These are syntactic bounds for every possible service reply, including arbitrary Get replies and failed reads. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow getClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

private noncomputable instance instPredicateDecidable {Q : Type} (predicate : Q → Prop) : DecidablePred predicate :=
  fun _ => Classical.propDecidable _

/-- Refusing the selected handle makes its reveal count zero for every requested handle. -/
theorem reveal_quiet (selected handle : Nat) :
    (revealKem (n := n) (source := source) (KemSK := KemSK) (some selected) handle).IsQueryBoundP
      (fun query => query = .inr selected) 0 := by
  simp only [revealKem, Option.some.injEq]
  split
  all_goals simp_all [isQueryBoundP_query_iff, isQueryBoundP_map_iff, eq_comm]


/-- Every answer branch refuses the selected reveal before any service call. -/
theorem answer_quiet (selected : Nat) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (request : Request)
    (opening : RegistrationNativeKemServerState.State n source) :
    (answer (KemSK := KemSK) created credential (some selected) request opening).IsQueryBoundP
      (fun query => query = .inr selected) 0 := by
  cases request
  all_goals try exact isQueryBoundP_pure _ _ _
  case beacon index field =>
    cases field
    all_goals try exact isQueryBoundP_pure _ _ _
    case kem =>
      cases found : opening.beacons[index]?
      all_goals simp only [answer, found]
      all_goals first | exact isQueryBoundP_pure _ _ _ | split
      all_goals first | exact reveal_quiet _ _ | exact isQueryBoundP_pure _ _ _


/-- No lower wrapper issues a pool reveal, for every possible Get and low reply. -/
theorem low_quiet (selected : Nat) (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : ClientState n source KemSK) :
    ((clientLow currentScope query).run before).IsQueryBoundP (fun query => query = .inr selected) 0 := by
  simp [clientLow, getClient, StateT.run, isQueryBoundP_query_bind_iff]


/-- The complete read wrapper issues no selected reveal, regardless of policy, opening, absence or refusal. -/
theorem read_quiet (selected : Nat) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (request : Request)
    (before : ClientState n source KemSK) :
    ((clientRead created credential policy (some selected) request).run before).IsQueryBoundP
      (fun query => query = .inr selected) 0 := by
  simp only [clientRead, getClient, StateT.run, isQueryBoundP_query_bind_iff]
  simp only [Sum.inl_ne_inr, not_false_eq_true, true_or, ite_false, true_and]
  intro opening
  split
  all_goals first
    | exact isQueryBoundP_pure _ _ _
    | simpa only [bind_pure_comp, isQueryBoundP_map_iff] using
        answer_quiet selected created credential request opening


#guard_full_output_values answer_quiet includes [reveal_quiet]
#guard_full_output_values read_quiet includes [answer_quiet]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.reveal_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.reveal_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.answer_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.answer_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.low_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.low_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.read_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.read_quiet
