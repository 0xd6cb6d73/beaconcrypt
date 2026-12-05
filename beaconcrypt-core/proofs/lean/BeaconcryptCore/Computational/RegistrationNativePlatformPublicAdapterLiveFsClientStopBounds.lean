-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries
/-! The actual ledger client is syntactically quiet for the selected KEM reveal, including every possible service reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger (clientLedger)
open RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries
variable {n : Nat} {KemSK Value : Type} {source : RegistrationNativeMldsa.Source}
private noncomputable instance instPredicateDecidable {Q : Type} (predicate : Q → Prop) : DecidablePred predicate :=
  fun _ => Classical.propDecidable _

/-- Arbitrary adaptive lower programs cannot issue a pool reveal through the low wrapper. -/
theorem low_program_quiet (selected : Nat)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : ClientState n source KemSK) :
    ((simulateQ (clientLow currentScope) work).run before).IsQueryBoundP (fun query => query = .inr selected) 0 := by
  exact (isQueryBoundP_false work 0).simulateQ_run_of_step
    (fun _ impossible => False.elim impossible)
    (fun query _ state => low_quiet selected currentScope query state) before

/-- Each literal ledger/read branch locally refuses the selected handle before any service call. -/
theorem ledger_quiet (selected : Nat) (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : ClientState n source KemSK) :
    ((clientLedger crypto created credential policy (some selected) serverKid bounds query).run before).IsQueryBoundP
      (fun query => query = .inr selected) 0 := by
  cases query with
  | inl query =>
    simpa only [clientLedger, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
      bind_pure_comp, isQueryBoundP_map_iff] using
      low_program_quiet selected (scope query before)
        ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P query).run before.ledger) before
  | inr request => exact read_quiet selected created credential policy request before

/-- The actual complete client never asks for the selected reveal, without a source-run restriction. -/
theorem selected_quiet (selected : Nat) (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (before : ClientState n source KemSK) :
    ((simulateQ (clientLedger crypto created credential policy (some selected) serverKid bounds) work).run before).IsQueryBoundP
      (fun query => query = .inr selected) 0 := by
  exact (isQueryBoundP_false work 0).simulateQ_run_of_step
    (fun _ impossible => False.elim impossible)
    (fun query _ state => ledger_quiet selected crypto created credential policy serverKid bounds query state) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.low_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.low_program_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.ledger_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.ledger_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.selected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.selected_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.selected_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.ledger_quiet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.ledger_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopBounds.low_program_quiet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.read_quiet]
