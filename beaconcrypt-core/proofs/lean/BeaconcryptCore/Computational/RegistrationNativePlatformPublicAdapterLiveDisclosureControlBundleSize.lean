-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal
import BeaconcryptCore.Computational.RegistrationNativePrekeyPublication
/-! The stronger live-disclosure control retains the actual complete source Bundle writer and the same native/platform/World state. Its successful public packet is the literal current serializer output; no initialized freshness or secrecy conclusion is asserted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal (reservePackets)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard
variable (hmac : HmacSha512)


/-- Every successful literal local Bundle returns a view serialized by the same actual current wire. -/
theorem local_view {n : Nat} {Auxiliary : Type} (index : Nat)
    (owners afterOwners : RegistrationNativeBeaconFrontend.State source)
    (env afterEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (bytes : Pqxdh.Bytes)
    (supported : ((.ok (some bytes), afterOwners), afterEnv) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n) (setup hmac) source RegistrationNativeConcreteCodec.wire index).run owners).run env)) :
    ∃ view, RegistrationNativeConcreteCodec.wire.encodeInit view = .Some bytes := by
  obtain ⟨_selected, published, _found, encoded, receipt⟩ := RegistrationNativePrekeyPublication.bundle_prekey
    (setup hmac) source RegistrationNativeConcreteCodec.wire index owners afterOwners env afterEnv bytes supported
  obtain ⟨view, written, _payload⟩ := receipt
  exact ⟨view, by simpa only [encoded] using written⟩

/-- The exact successful local source packet has its actual complete 1490-byte length. -/
theorem local_size {n : Nat} {Auxiliary : Type} (index : Nat)
    (owners afterOwners : RegistrationNativeBeaconFrontend.State source)
    (env afterEnv : RegistrationWorldAgreementCompiler.EnvState Auxiliary) (bytes : Pqxdh.Bytes)
    (supported : ((.ok (some bytes), afterOwners), afterEnv) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n) (setup hmac) source RegistrationNativeConcreteCodec.wire index).run owners).run env)) :
    bytes.length = 1490 := by
  obtain ⟨view, written⟩ := local_view hmac index owners afterOwners env afterEnv bytes supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded] at written
  injection written with same
  rw [← same]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter.encoded_length view

/-- The complete native wrapper retains the same exact source packet length. -/
theorem native_size {n : Nat} (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (index : Nat)
    (before after : RegistrationNativeExperiment.State n Unit source) (bytes : Pqxdh.Bytes)
    (supported : (.ok (some bytes), after) ∈ support
      ((RegistrationNativeExperiment.beacon (setup hmac) checks (representation hmac) created
        (RegistrationNativeBeaconFrontend.bundle (setup hmac) source RegistrationNativeConcreteCodec.wire index)).run before)) :
    bytes.length = 1490 := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨⟨⟨value, ownersAfter⟩, envAfter⟩, sourceAfter⟩, called, returned⟩ := supported
  have valueEq : value = .ok (some bytes) := congrArg Prod.fst returned.symm
  subst value
  have original : ((.ok (some bytes), ownersAfter), envAfter) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n) (setup hmac) source RegistrationNativeConcreteCodec.wire index).run before.beacons).run
        (RegistrationWorldAgreementCompiler.erase before.server.world)) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativeExperiment.trusted (setup hmac) checks (representation hmac) created source) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(((.ok (some bytes), ownersAfter), envAfter), sourceAfter), called, rfl⟩
  exact local_size hmac index before.beacons ownersAfter _ envAfter bytes original

/-- Every successful actual configured source Bundle returns the complete 1490-byte packet, with arbitrary prior native/platform state and the original source coin handler. -/
theorem bundle_size {n : Nat} (coins : QueryImpl unifSpec (StateT Unit ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (index : Nat)
    (before after : RegistrationNativeExperiment.State n Unit source) (previous next : Unit) (bytes : Pqxdh.Bytes)
    (supported : ((.ok (some bytes), after), next) ∈ support
      (((RegistrationNativePlatformExperiment.bundle coins (setup hmac) checks (representation hmac) created source
        (RegistrationNativePlatformConcreteSource.writer reservePackets) index).run before).run previous)) :
    bytes.length = 1490 := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleNormal.bundle] at supported
  have original : (.ok (some bytes), after) ∈ support
      ((RegistrationNativeExperiment.beacon (setup hmac) checks (representation hmac) created
        (RegistrationNativeBeaconFrontend.bundle (setup hmac) source RegistrationNativeConcreteCodec.wire index)).run before) := by
    apply OracleComp.support_simulateQ_run'_subset coins _ previous
    rw [StateT.run'_eq, support_map]
    exact ⟨((.ok (some bytes), after), next), supported, rfl⟩
  exact native_size hmac created index before after bytes original

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.local_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.local_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.local_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.local_size
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.native_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.native_size
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.bundle_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlBundleSize.bundle_size
