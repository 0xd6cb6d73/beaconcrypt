-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps
/-! Query charges of the actual capture-aware stopped client, before interpreting its indexed services. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow getClient)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (answer revealKem clientRead)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps (Active)
open RegistrationNativeKemBeaconFootprint (Kind)
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}

/-- Opening the concrete masked client spends no KEM capability. -/
theorem get_zero (kind : Kind) :
    (getClient (n := n) (source := source) (KemSK := KemSK)).IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK) kind) 0 := by
  simp [getClient, Active, isQueryBoundP_query_iff]

/-- Private metadata and capture observations preserve the low callback's actual create/no-reveal charge. -/
theorem low_step (kind : Kind)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : ClientState n source KemSK) :
    ((clientLow currentScope query).run before).IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK) kind)
      (if RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind query then 1 else 0) := by
  by_cases counted : RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind query
  all_goals simp [clientLow, getClient, StateT.run, isQueryBoundP_query_bind_iff, Active, counted]

/-- A narrow read answer issues at most one reveal and no create, including local refusal. -/
theorem answer_step (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (kind : Kind) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (opening : RegistrationNativeKemServerState.State n source) :
    (answer (KemSK := KemSK) created credential refused request opening).IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK) kind)
      (if kind = .reveal then 1 else 0) := by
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
        · unfold revealKem
          split
          · exact isQueryBoundP_pure _ _ _
          · rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
            intro charged
            simp only [Active] at charged
            simp [charged]
        · exact isQueryBoundP_pure _ _ _

/-- The actual Get/policy/history wrapper retains that same read capability bound for every opening. -/
theorem read_step (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (kind : Kind) (policy : Policy n source) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : ClientState n source KemSK) :
    ((clientRead created credential policy refused request).run before).IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK) kind)
      (if kind = .reveal then 1 else 0) := by
  unfold clientRead StateT.run
  rw [← Nat.zero_add (if kind = .reveal then 1 else 0)]
  apply isQueryBoundP_bind (get_zero kind)
  intro opening _reached
  split
  · exact isQueryBoundP_pure _ _ _
  · simpa only [bind_pure_comp, isQueryBoundP_map_iff] using answer_step created credential kind refused request opening

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.get_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.get_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.answer_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.answer_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.read_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.get_zero, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.answer_step]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientBills.low_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow]
