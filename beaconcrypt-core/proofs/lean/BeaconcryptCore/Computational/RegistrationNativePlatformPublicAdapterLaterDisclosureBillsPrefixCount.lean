-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixLow
import BeaconcryptCore.Computational.PqxdhFirstBeaconRecordCtx
/-! The actual archival native firstProgram inherits a total low-query allowance from the original public budget through its original secrecy ledger and Slice lowering. No first-phase callback or total-count premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- The original secrecy wrapper's per-class allowances sum to the complete native low-query allowance. -/
def PrefixLowCount (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget) : Nat :=
  ∑ kind : Fin 12, ∑ full : Fin 14, PqxdhDeploymentCompileSecrecy.wrapCost bounds kind full * budget.cap full
/-- The exact original public source firstProgram has its total query count from the admitted original public budget in either observation mode. -/
theorem prefix_first_total (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (budget : PqxdhDeploymentInterface.Budget)
    (respects : ∀ observation, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first observation))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial).IsTotalQueryBound
      (PrefixLowCount bounds budget) := by
  apply PqxdhFirstBeaconRecordCtx.total_of_kinds
    (fun query => RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)) _
    (fun kind => ∑ full : Fin 14, PqxdhDeploymentCompileSecrecy.wrapCost bounds kind full * budget.cap full)
  intro kind
  unfold RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram
    RegistrationNativePlatformPublicAdapterLedgerCompile.program
  exact RawCtxSourceOpen.simulate_bound RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    (fun query => RegistrationNativeLedgerCaps.coreKind query = kind)
    (RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.LowKind kind) _ _
    (RegistrationNativeLedgerCaps.wrap_bound setup.source.crypto _ initial.public.serverKeyId bounds mode
      (RegistrationNativePlatformPublicAdapterInterface.compile mode (first initial.public)) budget
      (RegistrationNativePlatformPublicAdapterInterface.compile_bound mode budget _ (respects initial.public)) kind)
    (RegistrationNativePlatformPublicAdapterLiveFsClientClassBills.lower_step kind)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixLowCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixLowCount
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_first_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_first_total
