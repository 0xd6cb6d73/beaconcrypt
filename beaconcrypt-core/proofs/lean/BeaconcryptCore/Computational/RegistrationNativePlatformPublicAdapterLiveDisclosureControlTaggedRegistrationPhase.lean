-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleOwnerPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold
/-! The actual registration control leaves its newly created Beacon in the exact InitSent phase installed by that same Bundle. Source Accept and Build preserve the whole owner table, including failed and refused completion results. No caller pending-phase or owner equation is supplied. This proves availability for Finish, not successful Finish or freshness. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reservePackets)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.beaconStandard
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)

private theorem accepted_owners (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (packet : registration.InitPacket)
    (application : Slice U8) (before : Native) (previous : Unit)
    (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program packet application)).run before).run previous)) :
    result.1.2.beacons = before.beacons := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨accepted, called, continued⟩ := supported
  have frame := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept sharedTag hmac created packet before previous accepted called
  cases reply : accepted.1.1 with
  | fail error | div =>
    simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    cases continued
    exact frame
  | ok optional => cases optional with
    | none =>
      simp only [reply, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
      cases continued
      exact frame
    | some handle =>
      simp only [reply, simulateQ_spec_query] at continued
      exact (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.build sharedTag hmac created handle (some application)
        accepted.1.2 accepted.2 result continued).trans frame

/-- Every complete actual Create/Bundle/Accept/Build control execution retains its genuinely created pending owner at the original public handle. -/
theorem pending (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (application : Slice U8)
    (before : Native) (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId application)).run before).run previous)) :
    ∃ owner initial oneTime, result.1.2.beacons[before.beacons.length]? = some owner ∧ owner.phase = .initSent initial oneTime := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createCall, continued⟩ := supported
  obtain ⟨owner, createReply, present, fresh, _binding, _publicKey, _createOwnership⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created credential
      edPin mlPin keyId before previous createdResult createCall
  rw [createReply] at continued
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨bundled, bundleCall, continued⟩ := continued
  obtain ⟨⟨raw, bundleReply⟩, _bundleOwnership⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle sharedTag hmac
    created credential before.beacons.length owner createdResult.1.2 present fresh createdResult.2 bundled bundleCall
  have actualBundle : ((.ok (some raw), bundled.1.2), bundled.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle before.beacons.length))).run createdResult.1.2).run createdResult.2) := by
    have same : ((.ok (some raw), bundled.1.2), bundled.2) = bundled := by rw [← bundleReply]
    exact same.symm ▸ bundleCall
  obtain ⟨packet, _identity, _keys, read, _identityRead, _tupleRead, _length⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published
    sharedTag hmac created credential before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw actualBundle
  have source : ((.ok (some raw), bundled.1.2), bundled.2) ∈ support
      (((RegistrationNativePlatformExperiment.bundle coins (setup sharedTag hmac) checks (representation sharedTag hmac) created source
        (RegistrationNativePlatformConcreteSource.writer reservePackets) before.beacons.length).run createdResult.1.2).run createdResult.2) := actualBundle
  obtain ⟨stored⟩ := RegistrationNativePlatformBundleOwnerPhase.native_bundle coins (setup sharedTag hmac) checks (representation sharedTag hmac) created
    (RegistrationNativePlatformConcreteSource.writer reservePackets) before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw source
  rw [bundleReply] at continued
  dsimp only at continued
  rw [read] at continued
  have frame := accepted_owners sharedTag hmac created packet application bundled.1.2 bundled.2 result continued
  exact ⟨stored.current, stored.cut.published.pending, stored.cut.oneTime, by rw [frame]; exact stored.found, stored.phase⟩

/-- The same literal initialized registration run both installs its real Server peer and retains its real pending Beacon for Finish. -/
theorem initialized (application : Slice U8) (one : application.val.length = 1)
    (outcome : Option (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.Result n))
    (supported : outcome ∈ support (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.profile sharedTag hmac application)) :
    ∃ result, outcome = some result ∧ (∃ encoded, result.1.1 = .ok (some (1#u64, encoded)) ∧ ∃ current peer,
      result.1.2.server.world.world.1.server = some current ∧ current.records.server.peers 1#u64 = some peer) ∧
      ∃ owner initial oneTime, result.1.2.beacons[0]? = some owner ∧ owner.phase = .initSent initial oneTime := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto sharedTag hmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal hmac
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildCold.profile, mem_support_bind_iff] at supported
  obtain ⟨packet, started, continued⟩ := supported
  obtain ⟨ready, returned, owned, owners, _pool, _sessions, consumed, counter, matching, _configured, selected, found, vacant, _sourceVacant⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields sharedTag hmac ⟨packet, started⟩
  change packet.1.ready = some ready at returned
  rw [returned] at continued
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨result, called, normal⟩ := continued
  rw [owned] at called
  have installed := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success sharedTag hmac ready.initial.created
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
    ready.initial.public.mldsaPublic ready.initial.public.serverKeyId application one ready.initial.state consumed counter matching
    selected found vacant () result called
  have retained := pending sharedTag hmac ready.initial.created
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize ready.initial.public.identity.ed25519)
    ready.initial.public.mldsaPublic ready.initial.public.serverKeyId application ready.initial.state () result called
  rw [owners, List.length_nil] at retained
  exact ⟨result, normal, installed, retained⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase.pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase.pending
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRegistrationPhase.initialized
