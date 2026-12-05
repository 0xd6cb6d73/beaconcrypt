-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBeaconBase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBeaconMaps
/-! Actual Finish preparation retains missing-owner and wrong-phase branches, mandatory pin-bound authentication, local terminal transition and real World aborts. Its existing source scope certificates are discharged internally through the actual World interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Value : Type} {base : OracleSpec I}

/-- Actual rejection preserves the literal reply and advances the original physical owner to Aborted. -/
theorem rejected_quiet (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconRejectedH owner reply).run owners).run env).run state).AllQueriesSatisfy NonReveal :=
  frontend_observed_quiet _ _ owners env state

/-- Every unsuccessful authentication result takes the actual abort branch or the pure stored-phase write-back before returning. -/
theorem prepare_choice_quiet (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((prepareChoiceH index owner oneTime reply).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  cases reply with
  | fail error => exact state_map_quiet3 _ _ (rejected_quiet owner _) owners env state
  | div => exact state_map_quiet3 _ _ (rejected_quiet owner _) owners env state
  | ok outcome => cases outcome with
    | Err previous => cases previous with
      | Rejected _ => exact state_map_quiet3 _ _ (fun owners env state => frontend_observed_quiet _ _ owners env state) owners env state
      | Aborted _ => exact state_map_quiet3 _ _ (rejected_quiet owner _) owners env state
    | Ok authenticated => exact allQueriesSatisfy_pure _ _

/-- Active preparation interprets the original prefix/authentication AST with its accepted scope fact. -/
theorem prepare_active_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((prepareActiveH setup index owner oneTime pending aborted packet).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet3
  · exact frontend_observed_quiet _ _
  · intro reply current environment before
    exact prepare_choice_quiet index owner oneTime reply current environment before

/-- Complete actual Finish preparation keeps all owner/phase/aborted-state outcomes. -/
theorem prepare_finish_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((prepareFinishH setup index packet).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet3
  · intro _ _ _
    exact allQueriesSatisfy_pure _ _
  · intro current localOwners environment before
    split
    · exact allQueriesSatisfy_pure _ _
    · split
      · split <;> try exact allQueriesSatisfy_pure _ _
        exact prepare_active_quiet setup _ _ _ _ _ _ _ _ _
      · exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.rejected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.rejected_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.prepare_choice_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.prepare_choice_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.prepare_active_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.prepare_active_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.prepare_finish_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.prepare_finish_quiet
