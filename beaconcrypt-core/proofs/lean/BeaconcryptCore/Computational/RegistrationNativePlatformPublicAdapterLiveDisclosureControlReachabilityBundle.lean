-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityEd
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
/-! The stronger live-disclosure control reaches actual successful Bundle publication for its same fresh generated owner. This retains source/world effects and does not assume a supplied packet or positive freshness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle
open BeaconcryptCore.Refinement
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



variable {n : Nat} {Auxiliary : Type}
open RegistrationNativeBeaconFrontend
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPublication (Successful callbacks)

/-- The full literal outgoing source reaches successful publication under every original callback reply and uniform draw. -/
theorem outgoing_success (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (owners : State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (result : (RustM (RegistrationBeaconInitExecutor.Result Pqxdh.Bytes) × State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (supported : result ∈ support (((simulateQ (outgoing (n := n) (setup hmac) source index owner)
      (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit ⟨owner.pin.binding⟩ (inputs (setup hmac) owner)
        ⟨PqxdhRootTableInitialization.rootArray ((setup hmac).dh.publicKey oneTime)⟩ owner.pin)).run owners).run env)) :
    Successful result.1.1 := by
  have publicReply : result.1.1 ∈ support (simulateQ (callbacks (n := n) hmac owner.identitySeed)
      (RegistrationBeaconInitExecutor.begin RegistrationNativeConcreteCodec.wire.encodeInit ⟨owner.pin.binding⟩ (inputs (setup hmac) owner)
        ⟨PqxdhRootTableInitialization.rootArray ((setup hmac).dh.publicKey oneTime)⟩ owner.pin)) := by
    rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityOutgoing.program_output hmac index owner _ owners env,
      support_map]
    exact ⟨result, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityEd.begin_success
    hmac owner.identitySeed owner.pin (inputs (setup hmac) owner) _ rfl result.1.1 publicReply

/-- A freshly returned concrete owner cannot refuse its first literal Bundle callback. -/
theorem bundle_success (index : Nat) (owner : Owner source)
    (owners : State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (present : owners[index]? = some owner) (fresh : owner.phase = .fresh)
    (result : (RustM (Option Pqxdh.Bytes) × State source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (supported : result ∈ support (((bundle (n := n) (setup hmac) source RegistrationNativeConcreteCodec.wire index).run owners).run env)) :
    ∃ bytes, result.1.1 = .ok (some bytes) := by
  simp only [bundle, StateT.run_bind, StateT.run_get, pure_bind, present, fresh] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨sampled, _sampled, published, called, continued⟩ := supported
  obtain ⟨finished, returned⟩ := outgoing_success hmac index owner sampled.1.1 sampled.1.2 sampled.2 published called
  simp only [returned, updatePhase, effect, StateT.run_bind, StateT.run_modify, StateT.run_lift,
    pure_bind, bind_pure_comp, StateT.run_map, support_map] at continued
  obtain ⟨_effectReply, _effect, final⟩ := continued
  exact ⟨finished.encoded, (congrArg (fun value => value.1.1) final).symm⟩

/-- The actual native wrapper retains the successful current packet reply, while all its complete source and World states continue normally. -/
theorem native_success (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (index : Nat) (owner : Owner source)
    (before : RegistrationNativeExperiment.State n Unit source)
    (present : before.beacons[index]? = some owner) (fresh : owner.phase = .fresh)
    (result : RustM (Option Pqxdh.Bytes) × RegistrationNativeExperiment.State n Unit source)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon (setup hmac) checks (representation hmac)
      created (bundle (setup hmac) source RegistrationNativeConcreteCodec.wire index)).run before)) :
    ∃ bytes, result.1 = .ok (some bytes) := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨⟨⟨reply, ownersAfter⟩, envAfter⟩, rawAfter⟩, called, returned⟩ := supported
  have original : ((reply, ownersAfter), envAfter) ∈ support
      (((bundle (n := n) (setup hmac) source RegistrationNativeConcreteCodec.wire index).run before.beacons).run
        (RegistrationWorldAgreementCompiler.erase before.server.world)) := by
    apply OracleComp.support_simulateQ_run'_subset
      (RegistrationNativeExperiment.trusted (setup hmac) checks (representation hmac) created source) _ before
    rw [StateT.run'_eq, support_map]
    exact ⟨(((reply, ownersAfter), envAfter), rawAfter), called, rfl⟩
  obtain ⟨bytes, success⟩ := bundle_success hmac index owner before.beacons _ present fresh _ original
  exact ⟨bytes, (congrArg Prod.fst returned).trans success⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.outgoing_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.outgoing_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.bundle_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.bundle_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.native_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityBundle.native_success
