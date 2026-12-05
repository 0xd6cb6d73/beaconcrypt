-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame
/-! Actual acceptance and completion share the same source state: the retained capability, complete pin, successor counter and vacant peer store are connected internally across the two literal typed callbacks. Local pre-Accept initialization/parser cuts remain explicit for composition with the genuine cold preparation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} (sharedTag : RootOutput) (hmac : HmacSha512)
local notation "Native" => RegistrationNativeExperiment.State n Unit source
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept

/-- This client retains the actual Accept reply and supplies precisely that session coordinate to its next Build. -/
def program (packet : registration.InitPacket) (application : Slice U8) :
    OracleComp RegistrationNativeRawAdapter.TypedSpec (RustM (Option (U64 × Pqxdh.Bytes))) := do
  let accepted ← RegistrationNativeRawAdapter.TypedSpec.query (.inr (.accept packet))
  match accepted with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok none => pure (.ok none)
  | .ok (some handle) => RegistrationNativeRawAdapter.TypedSpec.query (.inr (.build handle (some application)))

/-- The two literal callbacks install their actual first peer, deriving every intervening ownership and occupancy gate from the same execution. -/
theorem success (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (application : Slice U8) (one : application.val.length = 1)
    (before : Native) (empty : before.server.consumed = []) (counter : before.server.control = ⟨0#u64⟩)
    (matching : before.server.pin.public_key = credential.publicKey)
    (selected : PqxdhRecordLiftWorld.Server) (found : before.server.world.world.1.server = some selected)
    (vacant : ∀ key, selected.records.server.peers key = none)
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential) (program packet application)).run before).run previous)) :
    ∃ encoded, result.1.1 = .ok (some (1#u64, encoded)) ∧ ∃ current peer,
      result.1.2.server.world.world.1.server = some current ∧ current.records.server.peers 1#u64 = some peer := by
  simp only [program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨acceptedResult, called, continued⟩ := supported
  have acceptance : ∃ accepted, acceptedResult.1.1 = .ok (some before.server.sessions.length) ∧
      acceptedResult.1.2.server.sessions[before.server.sessions.length]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      accepted.binding.server_pin = acceptedResult.1.2.server.pin ∧
      accepted.pending.server_binding = acceptedResult.1.2.server.pin.binding := by
    apply RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields.operation (n := n)
      sharedTag hmac created credential packet identity keys identityRead tupleRead before empty previous acceptedResult
    exact called
  obtain ⟨accepted, reply, live, pin, binding⟩ := acceptance
  obtain ⟨counterFrame, pinFrame, storeFrame⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query (n := n)
    sharedTag hmac created credential (.inr (.accept packet)) trivial before previous acceptedResult called
  rw [reply] at continued
  simp only [simulateQ_spec_query] at continued
  have next : pqxdh.server_next_key_id acceptedResult.1.2.server.control = .ok (.Ok 1#u64) := by
    rw [counterFrame, counter]
    rfl
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild.operation (n := n) sharedTag hmac created
    before.server.sessions.length ⟨accepted⟩ application one acceptedResult.1.2 live 1#u64 selected next pin binding
    ((congrArg (fun value => value.public_key) pinFrame).trans matching)
    (storeFrame.trans found) (vacant 1#u64) acceptedResult.2 result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.success
