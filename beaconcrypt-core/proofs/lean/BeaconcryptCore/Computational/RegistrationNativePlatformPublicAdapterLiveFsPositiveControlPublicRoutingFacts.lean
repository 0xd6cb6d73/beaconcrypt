-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAcceptedPublicKeys
/-! Pure public routing data retained from the SAME accepted registration prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhDeploymentTranscript
open PqxdhDeploymentInterface (Entry)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)

/-- The original public candidate reads exactly the four fields of the SAME actual decoded packet. -/
theorem wire_init_candidate (wire : RegistrationNativeWire.Wire) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket) (decoded : RegistrationNativeWire.readInit wire bytes = some packet) :
    candidateOf (RegistrationNativeWire.ledgerCodec wire) bytes = some (RegistrationRootInput.candidate packet) := by
  simp [candidateOf, PqxdhRegistrationJointRawSignatures.candidate, RegistrationNativeWire.ledgerCodec,
    decoded, Option.bind_eq_bind, RegistrationRootInput.candidate]

/-- Only actual public bytes, their SAME verified tuple and the original roster head are retained; later entries remain arbitrary. -/
def PublicRoutingFacts (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List Entry) (roster : Roster) : Prop :=
  ∃ pin initBytes application keyId response packet identity keys responsePacket tail,
    transcript = routingTranscript pin initBytes application keyId response tail ∧
    RegistrationNativeWire.readInit wire initBytes = some packet ∧
    acceptedKeys crypto (RegistrationRootInput.candidate packet) = some (identity, keys) ∧
    RegistrationNativeWire.readResponse wire response.serialized = some responsePacket ∧
    roster.keys[0]? = some keys.pqKey ∧ roster.handles[0]? = some 0

/-- Appending any later actual original transcript suffix retains the SAME first registration/public routing witness. -/
theorem public_routing_append (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List Entry) (roster : Roster) (later : List Entry)
    (facts : PublicRoutingFacts crypto wire transcript roster) :
    PublicRoutingFacts crypto wire (transcript ++ later) roster := by
  rcases facts with ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    sameTranscript, decoded, verified, responseDecoded, keyHead, handleHead⟩
  refine ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail ++ later,
    ?_, decoded, verified, responseDecoded, keyHead, handleHead⟩
  rw [sameTranscript]
  simp only [routingTranscript, List.append_assoc]

/-- Original earliest public-key/handle matching returns the SAME four zero coordinates in either sender role. -/
theorem public_routing_link (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List Entry) (roster : Roster)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (facts : PublicRoutingFacts crypto wire transcript roster) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.link crypto wire transcript roster.keys roster.handles
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction) 0 = some ⟨0, 0, 0, 0⟩ := by
  rcases facts with ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    sameTranscript, decoded, verified, responseDecoded, keyHead, handleHead⟩
  have parsed := wire_init_candidate wire initBytes packet decoded
  have actualKey := routing_encapsulation_key crypto wire pin initBytes application keyId response tail
    (RegistrationRootInput.candidate packet) identity keys parsed verified
  rw [sameTranscript]
  exact routing_link_zero crypto wire direction pin initBytes application keyId response tail
    roster.keys roster.handles keys.pqKey actualKey keyHead handleHead

/-- Original Beacon-session lookup reads the SAME actual Build response and Finish bytes at session zero. -/
theorem public_routing_owner_session (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List Entry) (roster : Roster) (facts : PublicRoutingFacts crypto wire transcript roster) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession wire transcript 0 = some 0 := by
  rcases facts with ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    sameTranscript, decoded, verified, responseDecoded, keyHead, handleHead⟩
  rw [sameTranscript]
  exact routing_owner_session wire pin initBytes application keyId response tail responsePacket responseDecoded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wire_init_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.wire_init_candidate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.PublicRoutingFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.PublicRoutingFacts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_link

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_owner_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.public_routing_owner_session
