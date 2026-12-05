-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlConfiguration
open RegistrationNativePlatformPublicAdapterInitialPayloadControlStartup
open RegistrationNativePlatformPublicAdapterInitialPayloadControlClient (client)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.fallback beaconStandard serverStandard



variable {n : Nat} {Auxiliary Platform : Type}
open RegistrationNativeBeaconFrontend (Owner State)

/-- Every actual source constructor output contains precisely the owner appended from its reached original primitive replies. -/
theorem source_birth (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (result : (RustM (Option Nat) × State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (supported : result ∈ support (((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run owners).run env)) :
    ∃ identity prekey born worldOwner, result =
      ((.ok (some owners.length), owners ++ [RegistrationNativeBeaconBirth.owner setup source
        ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner]), env) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate.create_run] at supported
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨identity, _, prekey, _, born, _, worldOwner, _, returned⟩ := supported
  exact ⟨identity, prekey, born, worldOwner, returned⟩

/-- The actual native fresh handle points to that same generated keys, Server pin and fresh phase. -/
theorem native_birth (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativeExperiment.State n Unit source)
    (result : RustM (Option Nat) × RegistrationNativeExperiment.State n Unit source)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation
      created (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId)).run before)) :
    ∃ owner, result.1 = .ok (some before.beacons.length) ∧
      result.2.beacons[before.beacons.length]? = some owner ∧ owner.phase = .fresh ∧
      owner.pin.binding = ⟨edPin, keyId⟩ ∧ owner.pin.public_key = mlPin := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨⟨⟨reply, ownersAfter⟩, envAfter⟩, rawAfter⟩, called, returned⟩ := supported
  have original : ((reply, ownersAfter), envAfter) ∈ support
      (((RegistrationNativeBeaconFrontend.create (n := n) setup source edPin mlPin keyId).run before.beacons).run
        (RegistrationWorldAgreementCompiler.erase before.server.world)) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativeExperiment.trusted setup checks representation created source) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(((reply, ownersAfter), envAfter), rawAfter), called, rfl⟩
  obtain ⟨identity, prekey, born, worldOwner, normal⟩ := source_birth edPin mlPin keyId _ _ _ original
  refine ⟨RegistrationNativeBeaconBirth.owner setup source
    ⟨⟨edPin, keyId⟩, mlPin⟩ identity prekey born worldOwner,
    (congrArg Prod.fst returned).trans (congrArg (fun value => value.1.1) normal), ?_, rfl, rfl, rfl⟩
  have restored : result.2.beacons = ownersAfter := congrArg (fun value => value.2.beacons) returned
  have appended := congrArg (fun value => value.1.2) normal
  dsimp only at appended
  rw [restored, appended]
  simp

/-- Genuine platform lifting retains the same reached fresh native owner; source coins remain in the original primitive interpreter. -/
theorem platform_birth (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativeExperiment.State n Unit source) (previous : Platform)
    (result : (RustM (Option Nat) × RegistrationNativeExperiment.State n Unit source) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformExperiment.liftNative coins
      (RegistrationNativeExperiment.beacon setup checks representation
        created (RegistrationNativeBeaconFrontend.create setup source edPin mlPin keyId))).run before).run previous)) :
    ∃ owner, result.1.1 = .ok (some before.beacons.length) ∧
      result.1.2.beacons[before.beacons.length]? = some owner ∧ owner.phase = .fresh ∧
      owner.pin.binding = ⟨edPin, keyId⟩ ∧ owner.pin.public_key = mlPin := by
  apply native_birth created edPin mlPin keyId before result.1
  exact RegistrationNativePlatformHashReceipt.native_support coins _ _ previous result.2 supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.source_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.source_birth
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.native_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.native_birth
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.platform_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityBirth.platform_birth
