-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsLeaves
/-! The actual shared World effects use source coins or pure reached-state updates. Their stronger first-phase certificate retains hash caches, legacy resolution, installation guards and accounting, while excluding every cell-service constructor. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhRecordLiftInterface
variable {n : Nat}

/-- Counted World sampling keeps its exact source ProbComp and full updated World. -/
theorem sampled_only {A : Type} (work : ProbComp A) (state : WorldH n) :
    ((sampledH work).run state).AllQueriesSatisfy OnlyCoins :=
  allQueriesSatisfy_bind (coins_only _) (fun _ => allQueriesSatisfy_pure _ _)

/-- Legacy references retain the actual known branch or lazy seed-table sample. -/
theorem resolve_only (role : Role) (reference : KernelRef n) (state : WorldH n) :
    ((resolveH role reference).run state).AllQueriesSatisfy OnlyCoins := by
  exact match reference with
    | .known _ => allQueriesSatisfy_pure _ _
    | .hidden _ => allQueriesSatisfy_bind (sampled_only _ state) (fun _ => allQueriesSatisfy_pure _ _)

/-- Server installation retains the vacant-peer and one-use guards and its actual resolved state. -/
theorem server_install_only (keyId : U64) (binding : PeerBinding) (reference : KernelRef n)
    (state : WorldH n) :
    ((installServerRefH keyId binding reference).run state).AllQueriesSatisfy OnlyCoins := by
  simp only [installServerRefH, StateT.run]
  split
  · exact allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_bind (resolve_only _ _ state) (fun _ => allQueriesSatisfy_pure _ _)
    · exact allQueriesSatisfy_pure _ _

/-- Beacon installation retains the exact phase, one-use and reached-owner state transitions. -/
theorem beacon_install_only (owner : Nat) (shell : BeaconShell) (reference : KernelRef n)
    (state : WorldH n) :
    ((installBeaconRefH owner shell reference).run state).AllQueriesSatisfy OnlyCoins := by
  simp only [installBeaconRefH, StateT.run]
  split <;> first
    | exact allQueriesSatisfy_bind (resolve_only _ _ state) (fun _ => allQueriesSatisfy_pure _ _)
    | exact allQueriesSatisfy_pure _ _

/-- Every actual World capability uses only pure updates or its original source coin computation. -/
theorem capability_only (query : (CapabilitySpec n).Domain) (state : WorldH n) :
    ((capabilityH query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .peerPresent _ => allQueriesSatisfy_pure _ _
    | .ownerPresent _ => allQueriesSatisfy_pure _ _
    | .appendOwner _ _ _ => allQueriesSatisfy_pure _ _
    | .advanceOwner _ _ => by
      simp only [capabilityH, StateT.run]
      split <;> first
        | exact allQueriesSatisfy_pure _ _
        | (split <;> exact allQueriesSatisfy_pure _ _)
    | .installServer keyId binding reference => server_install_only keyId binding reference state
    | .installBeacon owner shell reference => beacon_install_only owner shell reference state
    | .hash _ => allQueriesSatisfy_bind (sampled_only _ state) (fun _ => allQueriesSatisfy_pure _ _)

/-- Original effect accounting precedes the same pure-or-source-coin capability implementation. -/
theorem effects_only (query : (EnvEffects n).Domain) (state : WorldH n) :
    ((effectsH query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .inl _ => sampled_only _ _
    | .inr _ => capability_only _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.sampled_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.resolve_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.resolve_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_install_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_install_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.capability_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.capability_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effects_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.effects_only
