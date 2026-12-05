-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields
import BeaconcryptCore.Computational.RegistrationNativeKemServerState
/-! The actual classical archival projection needs no KEM key or private-pool capability. The indexed KEM client already retains its own classical owner fields and actual Server ephemeral observation, so these projections commute with separating its private pool. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def beaconFields (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalNativeFields.beaconFields
    (PqxdhLiveKemBirth.empty : PqxdhLiveKemBirth.Pool Unit) index owner

/-- No private KEM pool entry affects the disclosed identity/prekey/one-time projection in any source phase. -/
theorem beacon_pool (pool : PqxdhLiveKemBirth.Pool KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) :
    RegistrationNativePlatformPublicAdapterArchivalNativeFields.beaconFields pool index owner = beaconFields index owner := by
  cases phase : owner.phase <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalNativeFields.beaconFields, beaconFields,
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phaseSecret, phase,
      RegistrationNativePlatformPublicAdapterArchivalCapture.scalar]

noncomputable def fields (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (client : RegistrationNativeKemServerState.State n source) : Archive :=
  [(.serverIdentity, .identity created.seed)] ++
    (List.range client.beacons.length).flatMap (fun index =>
      match client.beacons[index]? with
      | none => []
      | some owner => beaconFields index owner)

/-- Rejoining any private KEM pool preserves exactly the same actual classical boundary. -/
theorem fields_join (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (client : RegistrationNativeKemServerState.State n source) (pool : PqxdhLiveKemBirth.Pool KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created
      (RegistrationNativeKemServerState.toNative client pool) = fields created client := by
  unfold RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields fields
  simp only [RegistrationNativeKemServerState.toNative]
  apply congrArg (List.append [(RegistrationNativePlatformPublicAdapterArchivalCapture.Address.serverIdentity,
    RegistrationNativePlatformPublicAdapterArchivalCapture.ClassicalSecret.identity created.seed)])
  apply congrArg (fun callback : Nat → Archive => (List.range client.beacons.length).flatMap callback)
  funext index
  cases found : client.beacons[index]? with
  | none => rfl
  | some owner => exact beacon_pool pool index owner

/-- The actual Server generation observation is already part of the local client state; it does not inspect the private KEM pool. -/
noncomputable def ephemeral (client : RegistrationNativeKemServerState.State n source) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral
    (⟨client.server.world.auxiliary, PqxdhLiveKemBirth.empty,
      RegistrationNativePlatformSdkReification.worldBackend client.server.world.world.1⟩ :
      RegistrationNativePlatformSdkReification.Backend n Unit)

/-- Rejoining any KEM pool preserves precisely the same earlier honest Server scalar observation. -/
theorem ephemeral_join (client : RegistrationNativeKemServerState.State n source)
    (pool : PqxdhLiveKemBirth.Pool KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral
      (RegistrationNativeKemServerState.toNative client pool) = ephemeral client := rfl

/-- The counted indexed client's classical projection is the actual native projection before removing its private pool. -/
theorem fields_native (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (current : RegistrationNativeExperiment.State n KemSK source) :
    fields created (RegistrationNativeKemServerState.ofNative current) =
      RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created current :=
  (fields_join created (RegistrationNativeKemServerState.ofNative current) current.pool).symm

/-- Separating the private KEM pool preserves the actual source generation receipt. -/
theorem ephemeral_native (current : RegistrationNativeExperiment.State n KemSK source) :
    ephemeral (RegistrationNativeKemServerState.ofNative current) =
      RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral current := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.beacon_pool' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.beacon_pool

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral_native
