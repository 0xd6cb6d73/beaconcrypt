-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks
/-! The complete actual Create/Bundle/Accept/Build preparation derives its packet, session and first installed peer internally. Local starting-state fields are discharged by the separate literal cold constructor. This operational control alone does not assert live-disclosure freshness or secrecy. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
local notation "Native" => RegistrationNativeExperiment.State n Unit source
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept

/-- Each public reply supplies the next actual handle or packet; no source-private object is an input to this client. -/
noncomputable def program (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (application : Slice U8) :
    OracleComp RegistrationNativeRawAdapter.TypedSpec (RustM (Option (U64 × Pqxdh.Bytes))) := do
  let created ← RegistrationNativeRawAdapter.TypedSpec.query (.inr (.create edPin mlPin keyId))
  match created with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok none => pure (.ok none)
  | .ok (some index) =>
    let bundled ← RegistrationNativeRawAdapter.TypedSpec.query (.inr (.bundle index))
    match bundled with
    | .fail error => pure (.fail error)
    | .div => pure .div
    | .ok none => pure (.ok none)
    | .ok (some raw) =>
      match RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw with
      | none => pure (.ok none)
      | some packet => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program packet application

/-- Original source samples and all four literal callbacks reach a genuine installed peer; no completed Init, session or publication is supplied. -/
theorem success (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (application : Slice U8) (one : application.val.length = 1)
    (before : Native) (empty : before.server.consumed = []) (counter : before.server.control = ⟨0#u64⟩)
    (matching : before.server.pin.public_key = credential.publicKey)
    (selected : PqxdhRecordLiftWorld.Server) (found : before.server.world.world.1.server = some selected)
    (vacant : ∀ key, selected.records.server.peers key = none)
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (program edPin mlPin keyId application)).run before).run previous)) :
    ∃ encoded, result.1.1 = .ok (some (1#u64, encoded)) ∧ ∃ current peer,
      result.1.2.server.world.world.1.server = some current ∧ current.records.server.peers 1#u64 = some peer := by
  simp only [program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createCall, continued⟩ := supported
  obtain ⟨owner, createReply, present, fresh, _binding, _publicKey, createOwnership⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created credential
      edPin mlPin keyId before previous createdResult createCall
  obtain ⟨createCounter, createPin, createStore⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query
    sharedTag hmac created credential (.inr (.create edPin mlPin keyId)) trivial before previous createdResult createCall
  rw [createReply] at continued
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨bundled, bundleCall, continued⟩ := continued
  obtain ⟨⟨raw, bundleReply⟩, bundleOwnership⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle sharedTag hmac
    created credential before.beacons.length owner createdResult.1.2 present fresh createdResult.2 bundled bundleCall
  obtain ⟨bundleCounter, bundlePin, bundleStore⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query
    sharedTag hmac created credential (.inr (.bundle before.beacons.length)) trivial createdResult.1.2 createdResult.2 bundled bundleCall
  have actualBundle : ((.ok (some raw), bundled.1.2), bundled.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle before.beacons.length))).run createdResult.1.2).run createdResult.2) := by
    have same : ((.ok (some raw), bundled.1.2), bundled.2) = bundled := by rw [← bundleReply]
    exact same.symm ▸ bundleCall
  obtain ⟨packet, identity, keys, read, identityRead, tupleRead, _length⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published
    sharedTag hmac created credential before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw actualBundle
  have consumed : bundled.1.2.server.consumed = [] :=
    (congrArg (fun fields => fields.2.2.1) bundleOwnership).trans
      ((congrArg (fun fields => fields.2.2.1) createOwnership).trans empty)
  rw [bundleReply] at continued
  dsimp only at continued
  rw [read] at continued
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.success sharedTag hmac created packet identity keys identityRead tupleRead
    application one bundled.1.2 consumed (bundleCounter.trans (createCounter.trans counter))
    ((congrArg (fun value => value.public_key) bundlePin).trans ((congrArg (fun value => value.public_key) createPin).trans matching))
    selected (bundleStore.trans (createStore.trans found)) vacant bundled.2 result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success
