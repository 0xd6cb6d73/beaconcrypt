-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView
/-! Successful actual typed Build returns the same publicly decodable Response as its original source vector, candidate and stateful publication. This is data provenance for subsequent Finish, not liveness or authentication security. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reservePeer reserveFrame reservePackets erased)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open PqxdhSecretInputKdf (RootOutput HmacSha512)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "owned" => RegistrationNativeMldsa.owned source credential

/-- Actual successful Build bytes encode and decode one genuine Response view; no writer, parser or source-run premise is supplied. -/
theorem operation (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (raw : Pqxdh.Bytes)
    (before after : RegistrationNativeExperiment.State n Unit source) (previous next : Unit)
    (supported : ((.ok (some (assigned, raw)), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous)) :
    ∃ response, RegistrationNativeWire.readResponse RegistrationNativeConcreteCodec.wire raw = some (RegistrationNativeWire.responsePacket response) ∧
      RegistrationNativeConcreteCodec.wire.encodeResponse response = .Some raw := by
  obtain ⟨vector, bytes, called⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource.operation
    sharedTag hmac created handle application assigned raw before after previous next supported
  obtain ⟨_cut, _hashed, response, _candidate, _binding, _fields, encoded, decoded⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildResponseView.build coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      keyView () allocation erased reservePeer owned helper reservePackets handle application assigned vector before.server after.server previous next called
  exact ⟨response, by simpa only [bytes, RegistrationNativePlatformConcreteSource.wire] using decoded, by simpa only [bytes, RegistrationNativePlatformConcreteSource.wire] using encoded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildDecoded.operation
