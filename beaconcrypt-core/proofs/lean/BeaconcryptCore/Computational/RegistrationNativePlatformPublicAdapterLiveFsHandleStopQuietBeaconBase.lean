-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLayers
/-! Actual Beacon callbacks retain distinct owner, environment and observation/persistent state layers. Existing WorldOnly scope facts are interpreted through the actual shared World leaves; ordinary Beacon agreement coins and private KEM work remain source computations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhKemIndCca
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Value : Type} {base : OracleSpec I}

/-- The actual Beacon base lift preserves the same local owners/environment and full OM result. -/
theorem beacon_base_quiet (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (quiet : ∀ state, (work.run state).AllQueriesSatisfy NonReveal)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconBaseH work).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply state_lift_quiet3
  intro environment before
  exact state_lift_quiet2 work quiet environment before

/-- A source WorldOnly AST is interpreted over actual shared World effects, with no cell disclosure. -/
theorem frontend_observed_quiet
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (scope : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((frontendObservedH work scope).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply quiet_simulate_run _ (fun _ => True) _ _ (all_queries _)
  intro query _ before
  exact observed_lift_quiet _ (finish_native_quiet _ (world_quiet _ (effects_quiet query))) before

/-- Every original Beacon record callback supplies its own accepted WorldOnly scope certificate. -/
theorem beacon_records_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Spec.Domain) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : EnvH) (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconRecordsH setup wire query).run owners).run env).run state).AllQueriesSatisfy NonReveal :=
  frontend_observed_quiet _ _ owners env state

/-- Actual Beacon sampler coins retain their original native mask and World accounting. -/
theorem beacon_coins_quiet (query : unifSpec.Domain) (state : StateH n source P KemSK) :
    ((beaconCoinsH query).run state).AllQueriesSatisfy NonReveal :=
  finish_native_quiet _ (world_quiet _ (effects_quiet (.inl query))) state

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The saved owner supplies its actual backend operands; every classical/KEM primitive remains quiet. -/
theorem beacon_kernel_quiet
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime query).run state).AllQueriesSatisfy NonReveal := by
  rcases query with query | query
  · rcases query with query | query
    · exact quiet_simulate_run _ (fun _ => True) (fun coin _ => beacon_coins_quiet coin)
        _ (all_queries _) state
    · exact kem_quiet setup selected pairs publicKey challenge exposed (.inr query) state
  · exact allQueriesSatisfy_pure _ _

/-- The actual Beacon request journal changes locally before the actual primitive program. -/
theorem beacon_old_quiet (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconOldH setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet3
  · intro _ _ _
    exact allQueriesSatisfy_pure _ _
  · intro _ current environment before
    apply beacon_base_quiet
    intro observed
    apply observed_lift_quiet
    intro persistent
    exact quiet_simulate_run _ (fun _ => True)
      (fun request _ => beacon_kernel_quiet setup selected pairs publicKey challenge exposed owner oneTime request)
      _ (all_queries _) persistent

/-- Both actual root interception and ordinary agreement retain all three state layers. -/
theorem beacon_driver_quiet (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((((beaconDriverH setup selected pairs publicKey challenge exposed owner oneTime index query).run owners).run env).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl request => exact beacon_base_quiet _ (root_program_quiet setup.hmac index request) owners env state
  | inr request => exact beacon_old_quiet setup selected pairs publicKey challenge exposed owner oneTime request owners env state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_base_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_base_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_observed_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.frontend_observed_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_records_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_records_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_coins_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_coins_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_kernel_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_kernel_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_old_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_old_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_driver_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_driver_quiet
