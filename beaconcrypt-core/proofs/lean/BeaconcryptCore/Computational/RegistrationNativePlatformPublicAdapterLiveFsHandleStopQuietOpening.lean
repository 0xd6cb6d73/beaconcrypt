-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBeaconBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBeaconMaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBirth
/-! The actual first Beacon opening performs only its original record markers, cell derivation and commitment/opening callbacks. All malformed, rejected and source Rust outcomes remain, without assuming a valid root constructor or a payload/source equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)

/-- The actual cell opening retains separate chains/material and interprets its original commitment AST. -/
theorem opening_cell_quiet (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (committed : registration.BeaconRecordCommitment) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : EnvH) (state : List (Option Handle) × StateH n source P KemSK) :
    ((((openingCellH setup wire ready committed).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet3
  · exact beacon_base_quiet _ (observed_lift_quiet _ (reference_quiet ready.reference))
  · intro seedHandle current environment before
    split
    · exact allQueriesSatisfy_pure _ _
    · apply state_bind_quiet3
      · exact beacon_base_quiet _ (observed_lift_quiet _ (state_lift_quiet _ (birth_quiet setup.source true seedHandle)))
      · intro born current environment before
        cases born with
        | none => exact allQueriesSatisfy_pure _ _
        | some value =>
          obtain ⟨kernel, material⟩ := value
          apply continue_open_quiet
          intro advanced current environment before
          dsimp only
          apply continue_open_quiet
          intro transcript current environment before
          exact quiet_simulate_run3 _ (fun _ => True) (fun query _ => beacon_records_quiet setup wire query)
            _ (all_queries _) current environment before

/-- The actual ratchet phase reaches cell commitment only through its original record callback. -/
theorem opening_kdf_quiet (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (pending : registration.BeaconRecordKdf) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : EnvH) (state : List (Option Handle) × StateH n source P KemSK) :
    ((((openingKdfH setup wire ready pending).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply continue_open_quiet
  intro request current environment before
  apply state_bind_quiet3
  · exact beacon_records_quiet setup wire (.ratchetKdf request)
  · intro reply current environment before
    apply continue_open_result_quiet
    intro phase current environment before
    cases phase with
    | CommitmentRequested committed => exact opening_cell_quiet setup wire ready committed current environment before
    | KdfRequested pending => exact allQueriesSatisfy_pure _ _
    | AeadRequested pending => exact allQueriesSatisfy_pure _ _

/-- The actual initial request/resume keeps its admitted KDF phase and rejects every other phase purely. -/
theorem opening_initial_quiet (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((openingInitialH setup wire ready).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply continue_open_quiet
  intro initial current environment before
  apply continue_open_quiet
  intro request current environment before
  apply state_bind_quiet3
  · exact beacon_records_quiet setup wire (.initialKdf request)
  · intro reply current environment before
    apply continue_open_result_quiet
    intro phase current environment before
    cases phase with
    | KdfRequested pending => exact opening_kdf_quiet setup wire ready pending current environment before
    | CommitmentRequested committed => exact allQueriesSatisfy_pure _ _
    | AeadRequested pending => exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.opening_cell_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.opening_cell_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.opening_kdf_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.opening_kdf_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.opening_initial_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.opening_initial_quiet
