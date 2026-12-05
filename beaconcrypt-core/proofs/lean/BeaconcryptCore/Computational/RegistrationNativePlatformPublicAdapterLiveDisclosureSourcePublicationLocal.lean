-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryRosterRun
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedSupport
/-! Current source typed callbacks retain immutable owner metadata and actual concrete Init identities. Local raw successful acceptance also retains its actual decoded input packet. These source laws preserve all current failures, platform effects and callback states and add no caller whole-run premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame (Extension introduced)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter (rawIntroduced)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)




local notation "AuditState" => RegistrationNativePlatformPublicAdapterAuditLowModel.State n KemSK P source
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "actual" => RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential
local notation "ordinary" => RegistrationNativePlatformOrdinaryExperiment.handler (n := n) setup checks RegistrationNativeConcreteCodec.wire
  RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
  configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
  configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
  (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
  (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The current configured typed source is exactly its existing proved corrected ordinary controller, using the four original primitive-object contracts. -/
theorem typed_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    actual query = RegistrationNativePlatformPackedState.pack (ordinary query) := by
  unfold RegistrationNativePlatformPublicAdapterAuditModel.typed RegistrationNativePlatformPublicAdapterRawModel.typed
  rw [RegistrationNativePlatformExtractedExperiment.handler_source setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional]

omit [PublicWrapperPlatform.CryptoOperations] in
/-- An actual successful raw current acceptance necessarily parsed that exact raw input; malformed input cannot create a session. -/
theorem raw_parsed (input : Slice U8) (before after : AuditState) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterAuditModel.raw configuration created credential
        (.inr (.accept (TranscriptAuthParts.absSlice input)))).run before)) :
    ∃ packet, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) = some packet := by
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice input) with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterAuditModel.raw, RegistrationNativeRawAdapter.handler,
      QueryImpl.apply_compose, RegistrationNativeRawAdapter.adapter, parsed, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at supported
  | some packet => exact ⟨packet, rfl⟩

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every actual configured typed callback retains the complete immutable earlier source owner metadata, including all credential aliases. -/
theorem typed_prefix (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : Native × P)
    (reply : RegistrationNativeRawAdapter.TypedSpec.Range query) (after : Native × P)
    (supported : (reply, after) ∈ support ((actual query).run before)) :
    RegistrationNativeOwnerRoster.Prefix before.1.beacons after.1.beacons := by
  rw [typed_source] at supported
  exact RegistrationNativePlatformOrdinaryRosterRun.typed_prefix setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) query before (reply, after) supported

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Successful actual source Init publication decodes to that callback's original owner identity and prekey, retaining the concrete stateful writer. -/
theorem typed_bundle (index : Nat) (before after : Native × P) (bytes : Pqxdh.Bytes)
    (supported : (.ok (some bytes), after) ∈ support ((actual (.inr (.bundle index))).run before)) :
    ∃ owner packet, before.1.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet ∧
      (PqxdhRefinement.absBytes packet.pre_key).drop 64 = PqxdhEd25519EufCma.prekeyMessage (PqxdhPhase2InputBytes.word owner.prekeyPublic) ∧
      PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some (setup.joint.publicKeys owner.identitySeed).ed25519 := by
  rw [typed_source] at supported
  simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map] at supported
  obtain ⟨packet, called, same⟩ := supported
  have replyEq : packet.1.1 = .ok (some bytes) := congrArg Prod.fst same
  change ((packet.1.1, packet.1.2), packet.2) ∈ _ at called
  rw [replyEq] at called
  exact RegistrationNativePlatformNativeBundleFields.bundle RegistrationNativePlatformMldsaProgram.coins setup checks
    configuration.agreement.representation created configuration.reservePackets index before.1 packet.1.2 before.2 packet.2 bytes called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.raw_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.raw_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_bundle
