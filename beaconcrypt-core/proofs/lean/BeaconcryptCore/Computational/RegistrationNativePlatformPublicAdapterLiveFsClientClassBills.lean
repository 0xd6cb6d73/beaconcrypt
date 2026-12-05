-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Literal low callback class bills for the original public ledger, including oversized admission refusal and the original shared-bit test/fresh programs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills
variable {Reader Response : Type}

def LowKind (kind : Fin 12) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Prop :=
  RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) = kind
instance (kind : Fin 12) : DecidablePred (LowKind kind) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- One actual Slice-admitting lower command retains its original callback class allowance. -/
theorem lower_step (kind : Fin 12) (selected : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower selected).IsQueryBoundP (LowKind kind)
      (if RegistrationNativeLedgerCaps.coreKind selected = kind then 1 else 0) := by
  rcases selected with coin | command
  · simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      LowKind, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]
    intro counted
    simp [counted]
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    all_goals repeat first
      | split
      | simp_all [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, LowKind,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
          RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedgerCaps.coreKind,
          RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
          PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]

/-- The literal public ledger preserves every original wrapper class bill at any ledger state. -/
theorem original_step (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (kind : Fin 12) (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (before : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds mode query).run before).IsQueryBoundP
      (LowKind kind) (PqxdhDeploymentCompileSecrecy.wrapCost bounds kind
        (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
  rw [QueryImpl.apply_compose, ← QueryImpl.simulateQ_mapStateTBase_run]
  apply RawCtxSourceOpen.simulate_bound _ (fun selected => RegistrationNativeLedgerCaps.coreKind selected = kind) (LowKind kind) _ _ ?_
    (lower_step kind)
  cases mode with
  | O =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query]
    exact RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds kind _ before
  | P =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.apply_compose,
      RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query,
      RegistrationNativeInterface.observe_project, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
    exact RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds kind _ before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.lower_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.lower_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.original_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.lower_step,
  BeaconcryptCore.Computational.RegistrationNativeLedgerCaps.step_bound]
