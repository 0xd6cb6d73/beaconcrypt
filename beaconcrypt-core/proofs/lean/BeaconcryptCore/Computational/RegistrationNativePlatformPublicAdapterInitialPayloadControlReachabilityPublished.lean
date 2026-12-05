-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
import BeaconcryptCore.Computational.PqxdhDeploymentPublishedTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityOutgoing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCreate
import BeaconcryptCore.Computational.RegistrationNativeBeaconCreateEntry
import BeaconcryptCore.Computational.RegistrationNativeBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativeMldsaSubstitution
import BeaconcryptCore.Computational.RegistrationWorldAuthentication
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublished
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



open PqxdhRefinement
open PqxdhEd25519EufCma
variable {n : Nat}
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "codec" => RegistrationNativeWire.ledgerCodec wire
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "Native" => RegistrationNativeExperiment.State n Unit source

/-- The same actual dynamic source Bundle bytes decode to both the source-authenticating tuple and the unchanged broad public accepted-key test. -/
theorem published (coins : QueryImpl unifSpec (StateT Unit ProbComp)) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (index : Nat) (before after : Native) (previous next : Unit) (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), after), next) ∈ support
      (((RegistrationNativePlatformExperiment.bundle coins setup checks configuration.agreement.representation
        created source writer index).run before).run previous)) :
    ∃ packet identity keys, RegistrationNativeWire.readInit wire raw = some packet ∧
      parseIdentity (absBytes packet.identity_key) = some identity ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate packet) = some (identity, keys) := by
  obtain ⟨owner, packet, _found, decoded, _prekey, identity⟩ := RegistrationNativePlatformNativeBundleFields.bundle
    coins setup checks configuration.agreement.representation created configuration.reservePackets index before after previous next raw supported
  obtain ⟨tupleOwner, scalar, _tupleOwner, tuple⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple.bundle
    coins setup checks configuration.agreement.representation created configuration.reservePackets index before after previous next raw supported
  have candidate : PqxdhDeploymentTranscript.candidateOf codec raw = some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, decoded, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some] at tuple
  exact ⟨packet, (setup.joint.publicKeys owner.identitySeed).ed25519,
    ⟨PqxdhPhase2InputBytes.word tupleOwner.prekeyPublic, setup.dh.publicKey scalar, tupleOwner.kemPublic⟩,
    decoded, identity, tuple,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.accepted_keys packet _ _ identity tuple⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublished

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublished.published' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublished.published
