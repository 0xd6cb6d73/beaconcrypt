-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInterface
import BeaconcryptCore.Refinement.AdapterPublicWrapperState
import BeaconcryptCore.Computational.RawCtxProtocolReveals
/-! Actual source-phase secret projections and the phase-guarded native read counterpart. Historical KEM-pool contents cannot resurrect a disposed source field. All field correspondences use existing object/material ownership relations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
open BeaconcryptCore.Refinement
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {KemSK : Type} {source : RegistrationNativeMldsa.Source}

def beaconSecret (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (field : BeaconField) (state : beaconcrypt_public_wrapper.beacon.BeaconState) : Option (Secret source KemSK) :=
  match field, state with
  | .prekey, .Fresh _ pair _ | .prekey, .FreshWithCoins _ pair _ _ | .prekey, .InitSent _ pair _ _ =>
      some (.dh (view.kxSecret pair.secret_key))
  | .oneTime, .FreshWithCoins _ _ pair _ | .oneTime, .InitSent _ _ pair _ =>
      some (.dh (view.kxSecret pair.secret_key))
  | .kem, .Fresh _ _ pair | .kem, .FreshWithCoins _ _ _ pair | .kem, .InitSent _ _ _ pair =>
      some (.kem (view.kemSecret pair.secret_key))
  | _, _ => none

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret BeaconField RecordOwner beaconSecret)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

/-- Native owner records retain provenance; only their actual live phase grants a read capability. -/
def phaseSecret (pool : PqxdhLiveKemBirth.Pool KemSK)
    (field : BeaconField) (owner : RegistrationNativeBeaconFrontend.Owner source) : Option (Secret source KemSK) :=
  match field, owner.phase with
  | .prekey, .fresh | .prekey, .freshWithCoins _ | .prekey, .initSent _ _ => some (.dh owner.prekeyScalar)
  | .oneTime, .freshWithCoins scalar | .oneTime, .initSent _ scalar => some (.dh scalar)
  | .kem, .fresh | .kem, .freshWithCoins _ | .kem, .initSent _ _ =>
      (pool.keys[owner.kemHandle]?).map fun pair => .kem pair.2
  | _, _ => none

def beaconKernel : beaconcrypt_public_wrapper.beacon.BeaconState → Option ratchet.concrete.ConcreteRatchetKernel
  | .Established _ _ manager => manager.refined.kernel
  | _ => none

def worldKernel : Option PqxdhRecordLiftBeacon.Phase → Option ratchet.concrete.ConcreteRatchetKernel
  | some (.established _ current) => some current
  | _ => none

def kernel (owner : RecordOwner) (native : RegistrationNativeExperiment.State n KemSK source) :
    Option ratchet.concrete.ConcreteRatchetKernel :=
  match owner with
  | .serverPeer identifier => native.server.world.world.1.server.bind fun server =>
      (server.records.server.peers identifier).map RawCtxServerRouting.Peer.kernel
  | .beacon index => (native.beacons[index]?).bind fun beacon =>
      worldKernel native.server.world.world.1.owners[beacon.worldOwner]?

noncomputable def read (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (request : Request)
    (native : RegistrationNativeExperiment.State n KemSK source) : Option (Secret source KemSK) :=
  match request with
  | .identity .server => some (.identity created.seed)
  | .mldsa .server => some (.mldsa credential.secret)
  | .identity (.beacon index) => (native.beacons[index]?).map fun owner => .identity owner.identitySeed
  | .mldsa (.beacon _) => none
  | .beacon index field => (native.beacons[index]?).bind fun owner => phaseSecret native.pool field owner
  | .tokenRoot session => (native.server.sessions[session]?).join.map fun token => .chain token.agreement.root
  | .tokenInput session => (native.server.sessions[session]?).join.map fun token => .rootInput token.agreement.pending.root_key_input
  | .sendChain owner => (kernel owner native).map fun current => .chain current.refined.send_chain
  | .receiveChain owner => (kernel owner native).map fun current => .chain current.refined.receive_chain
  | .skipped owner sequence => (kernel owner native).bind fun current =>
      match RawCtxProtocolReveals.skippedKey current sequence with
      | .None => none
      | .Some value => some (.material value)

omit platform in
/-- A retained KEM source object reads its exact owned private slot; public-key equality never searches for a different key. -/
theorem kem_secret (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (pool : PqxdhLiveKemBirth.Pool KemSK) (stored : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (handle : Nat) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (related : AdapterPublicWrapperState.KemPair view pool stored handle publicKey) :
    (pool.keys[handle]?).map (fun pair => (Secret.kem pair.2 : Secret source KemSK)) =
      some (.kem (view.kemSecret stored.secret_key)) := by
  rw [related.2]
  rfl

omit platform in
/-- Every phase-sensitive native read equals the same field of the actual source state, including KEM disposal and missing one-time material. -/
theorem phase_secret (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (pool : PqxdhLiveKemBirth.Pool KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (stored : beaconcrypt_public_wrapper.beacon.BeaconState) (world : Option PqxdhRecordLiftBeacon.Phase)
    (related : AdapterPublicWrapperState.Phase view pool owner stored world) (field : BeaconField) :
    beaconSecret view field stored = phaseSecret pool field owner := by
  cases stored
  all_goals cases native : owner.phase
  all_goals simp_all only [AdapterPublicWrapperState.Phase]
  all_goals cases field
  all_goals simp_all [beaconSecret, phaseSecret, AdapterPublicWrapperState.KxPair, AdapterPublicWrapperState.KemPair]

omit platform in
/-- The actual source retained kernel equals its current native world slot under the phase relation. -/
theorem phase_kernel (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (pool : PqxdhLiveKemBirth.Pool KemSK) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (stored : beaconcrypt_public_wrapper.beacon.BeaconState) (world : Option PqxdhRecordLiftBeacon.Phase)
    (related : AdapterPublicWrapperState.Phase view pool owner stored world) :
    beaconKernel stored = worldKernel world := by
  cases stored
  all_goals cases native : owner.phase
  all_goals simp_all [AdapterPublicWrapperState.Phase, beaconKernel, worldKernel]
  rcases related with ⟨_, _, current, retained, rfl⟩
  exact retained

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kem_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kem_secret
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_secret
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.phase_kernel
