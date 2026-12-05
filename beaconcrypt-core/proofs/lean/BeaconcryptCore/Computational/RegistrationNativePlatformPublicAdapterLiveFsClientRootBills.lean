-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds
/-! Every actual root-family query of the stopped client is charged to its original Accept/Finish callback. Reads, Get and capture metadata add none. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow getClient)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (answer revealKem clientRead)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds (Active)
open RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets (LowAgreement)
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}


/-- The actual masked client getter has no private root query. -/
theorem get_zero :
    (getClient (n := n) (source := source) (KemSK := KemSK)).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) 0 := by
  simp [getClient, Active, isQueryBoundP_query_iff]

/-- A captured lower callback keeps exactly its actual Accept/Finish root allowance. -/
theorem low_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : ClientState n source KemSK) :
    ((clientLow currentScope query).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) (if LowAgreement query then 1 else 0) := by
  by_cases counted : LowAgreement query
  all_goals simp [clientLow, getClient, StateT.run, isQueryBoundP_query_bind_iff, Active, counted]

/-- Even an unrestricted pool reveal introduces no root-family call. -/
theorem reveal_zero (refused : Option Nat) (handle : Nat) :
    (revealKem (n := n) (source := source) (KemSK := KemSK) refused handle).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) 0 := by
  unfold revealKem
  split
  · exact isQueryBoundP_pure _ _ _
  · simp [isQueryBoundP_map_iff, isQueryBoundP_query_iff, Active]

/-- Every actual narrow read answer introduces no root-family query. -/
theorem answer_zero (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (opening : RegistrationNativeKemServerState.State n source) :
    (answer (KemSK := KemSK) created credential refused request opening).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) 0 := by
  cases request
  all_goals try exact isQueryBoundP_pure _ _ _
  case beacon index field =>
    cases field
    all_goals try exact isQueryBoundP_pure _ _ _
    case kem =>
      cases found : opening.beacons[index]? with
      | none =>
        simp only [answer, found]
        exact isQueryBoundP_pure _ _ _
      | some owner =>
        simp only [answer, found]
        split
        · exact reveal_zero refused owner.kemHandle
        · exact isQueryBoundP_pure _ _ _

/-- The complete Get, policy, refusal and history read wrapper introduces no root-family query. -/
theorem read_zero (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : ClientState n source KemSK) :
    ((clientRead created credential policy refused request).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) 0 := by
  unfold clientRead StateT.run
  apply isQueryBoundP_bind (m := 0) (get_zero (n := n) (source := source) (KemSK := KemSK))
  intro opening _reached
  split
  · exact isQueryBoundP_pure _ _ _
  · simpa only [bind_pure_comp, isQueryBoundP_map_iff] using answer_zero created credential refused request opening

/-- Arbitrary adaptive lower programs retain their original agreement callback bill. -/
theorem low_bound (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP LowAgreement cap) (before : ClientState n source KemSK) :
    ((simulateQ (clientLow currentScope) work).run before).IsQueryBoundP
      (Active (n := n) (source := source) (KemSK := KemSK)) cap :=
  bounded.simulateQ_run_of_step
    (fun query charged current => by simpa only [charged, ite_true] using low_step currentScope query current)
    (fun query quiet current => by simpa only [quiet, ite_false] using low_step currentScope query current) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.get_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.get_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.reveal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.reveal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.answer_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.answer_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.read_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.read_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.read_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.get_zero, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.answer_zero]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientRootBills.low_step]
