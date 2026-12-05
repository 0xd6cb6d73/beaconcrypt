-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion
/-! Exact source occupancy queries preserve the complete native Server and peer store while charging their original administrative request. A vacant actual World peer entry produces false, before the real peer reservation and first-record controller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent
variable {n : Nat}
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)

def after (identifier : U64) (before : Server) : Server :=
  {before with world := {before.world with world :=
    (PqxdhRecordLiftWorld.chargeEffect (.inr (.peerPresent identifier)) before.world.world.1, before.world.world.2)}}

/-- The literal outer source occupancy action returns false and its exact charged poststate at a genuinely vacant peer. -/
theorem vacant (identifier : U64) (before : Server) (selected : PqxdhRecordLiftWorld.Server)
    (found : before.world.world.1.server = some selected)
    (free : selected.records.server.peers identifier = none) :
    (RegistrationNativePlatformCompletionSdk.nativePresent coins identifier).run before = pure (false, after identifier before) := by
  unfold RegistrationNativePlatformCompletionSdk.nativePresent RegistrationNativePlatformServerSdk.world
    RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformServerCompletion.liftNative
    RegistrationWorldServerCompletion.capability PqxdhRecordLiftWorld.effects
  dsimp only [StateT.run, PqxdhRecordLiftWorld.chargeEffect]
  simp only [PqxdhRecordLiftWorld.capability, found, Option.bind_some, free, Option.isSome_none,
    map_pure, simulateQ_pure]
  simp only [after, PqxdhRecordLiftWorld.chargeEffect, found]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.vacant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPresent.vacant
