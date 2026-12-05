-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietPrepare
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietOpening
/-! Actual Beacon post-processing keeps source application-copy failures, physical installation, public phase update and abort branches. No relationship between public index and physical world owner is assumed, and each branch retains all prior actual callback effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- The real local phase update supplies its original accepted WorldOnly modify certificate. -/
theorem beacon_phase_quiet (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconPhaseH index phase).run owners).run env).run state).AllQueriesSatisfy NonReveal :=
  frontend_observed_quiet _ _ owners env state

/-- Typed physical installation retains its exact source World vacancy/mask/accounting update. -/
theorem beacon_install_kernel_quiet (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (state : StateH n source P KemSK) :
    ((beaconInstallKernelH owner shell kernel).run state).AllQueriesSatisfy NonReveal := by
  apply finish_native_quiet
  intro before
  apply world_quiet
  intro _
  exact allQueriesSatisfy_pure _ _

/-- Actual application copying precedes physical install and only success publishes the local phase. -/
theorem beacon_complete_install_quiet (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (completed : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconInstallH index owner completed).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  unfold beaconInstallH
  split <;> try exact allQueriesSatisfy_pure _ _
  apply state_bind_quiet3
  · exact beacon_base_quiet _ (observed_lift_quiet _ (beacon_install_kernel_quiet _ _ _))
  · intro installed current environment before
    cases installed with
    | false => exact rejected_quiet owner _ current environment before
    | true =>
      apply state_bind_quiet3
      · exact beacon_phase_quiet _ _
      · intro _ _ _ _
        exact allQueriesSatisfy_pure _ _

/-- The complete actual post controller preserves every agreement/opening/abort/installation result. -/
theorem beacon_post_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconPostH setup wire index owner ready).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  cases ready with
  | fail error => exact rejected_quiet owner _ owners env state
  | div => exact rejected_quiet owner _ owners env state
  | ok optional => cases optional with
    | none => exact rejected_quiet owner _ owners env state
    | some ready =>
      apply state_bind_quiet3
      · exact opening_initial_quiet setup wire ready
      · intro opened current environment before
        cases opened with
        | fail error => exact rejected_quiet owner _ current environment before
        | div => exact rejected_quiet owner _ current environment before
        | ok outcome => cases outcome with
          | Err aborted => exact rejected_quiet owner _ current environment before
          | Ok completed => exact beacon_complete_install_quiet index owner completed current environment before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_phase_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_phase_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_install_kernel_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_install_kernel_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_complete_install_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_complete_install_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_post_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_post_quiet
