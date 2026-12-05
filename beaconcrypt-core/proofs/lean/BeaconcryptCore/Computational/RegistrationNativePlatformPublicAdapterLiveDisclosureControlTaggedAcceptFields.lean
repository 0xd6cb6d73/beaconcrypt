-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
/-! The actual typed source Accept callback retains its exact new one-use capability and internally computed current-pin/pending-binding gates for subsequent Build. The original parsed-accept counter, World/platform effects and every sampled source reply remain joint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept

/-- Literal typed Accept returns and stores the same newly accepted capability with both complete Build owner gates. -/
theorem operation (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential source) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : RegistrationNativeExperiment.State n Unit source) (empty : before.server.consumed = [])
    (previous : Unit) (result : (RustM (Option Nat) × RegistrationNativeExperiment.State n Unit source) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created owned (.inr (.accept packet))).run before).run previous)) :
    ∃ accepted, result.1.1 = .ok (some before.server.sessions.length) ∧
      result.1.2.server.sessions[before.server.sessions.length]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) ∧
      accepted.binding.server_pin = result.1.2.server.pin ∧ accepted.pending.server_binding = result.1.2.server.pin.binding := by
  change result ∈ support (do
    let inner ← ((RegistrationNativePlatformSourceAccept.accept coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      checks reserveRegistration RegistrationNativePlatformPublicAdapterRouting.route source.verify
      (representation sharedTag hmac) created packet).run before.server).run previous
    pure ((inner.1.1, {before with parsedAccepts := before.parsedAccepts + 1, server := inner.1.2}), inner.2)) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  obtain ⟨accepted, reply, live, pin, binding⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptPin.accept sharedTag hmac _ RegistrationNativePlatformPublicAdapterRouting.route
      created packet identity keys identityRead tupleRead before.server empty previous inner called
  refine ⟨accepted, (congrArg (fun value => value.1.1) returned).trans reply, ?_, ?_, ?_⟩
  · exact (congrArg (fun value => value.1.2.server.sessions[before.server.sessions.length]?) returned).trans live
  · exact pin.trans (congrArg (fun value => value.1.2.server.pin) returned).symm
  · exact binding.trans (congrArg (fun value => value.1.2.server.pin.binding) returned).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields.operation
