-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublicRoutingFacts
/-! Pure transcript facts for the registration prefix of the record reachability fixture. A public transcript has the registration shape when it starts with the five successful registration entries of `routingTranscript` (Create of owner 0, Bundle of owner 0, Accept of the published bytes returning session 0, Build of session 0, Finish of owner 0 on the Build response), followed by any further entries, where the accepted bytes decode to an Init packet whose identity and public key tuple pass the public accepted-key test with the given PQ key and the Build response decodes. Every lookup the live forward-secrecy witness makes at session or owner 0 reads only this prefix: the Finish input and Build response of owner and session 0, the parsed accept ordinal of session 0, the encapsulation key of session 0, the Beacon owner's session and the KEM linkage. So appending further entries (more sends, raw receives, reads or a Test) changes none of them, and with a roster whose first key is the PQ key and whose first owner holds KEM creation 0 the linkage of either tested handle is the zero coordinate. No probability, freshness or secrecy statement is made. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape
open PqxdhDeploymentTranscript
open PqxdhDeploymentInterface (Entry)
open RegistrationNativePlatformPublicAdapterLiveFsPositiveControl (routingTranscript routing_transcript_fields
  routing_owner_session routing_encapsulation_key routing_link_zero wire_init_candidate PublicRoutingFacts)
open RegistrationNativePlatformPublicAdapterLiveFsWitness (ownerSession link)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (Roster)

/-- The registration shape of a public transcript with Beacon PQ key `key`. -/
def Shape (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript : List Entry)
    (key : PqxdhKemIndCca.MlKem768PublicKey) : Prop :=
  ∃ pin initBytes application keyId response packet identity keys responsePacket tail,
    transcript = routingTranscript pin initBytes application keyId response tail ∧
    RegistrationNativeWire.readInit wire initBytes = some packet ∧
    acceptedKeys crypto (RegistrationRootInput.candidate packet) = some (identity, keys) ∧
    RegistrationNativeWire.readResponse wire response.serialized = some responsePacket ∧
    keys.pqKey = key

/-- Appending any later entries keeps the registration shape. -/
theorem shape_append (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript later : List Entry)
    (key : PqxdhKemIndCca.MlKem768PublicKey) (shaped : Shape crypto wire transcript key) :
    Shape crypto wire (transcript ++ later) key := by
  obtain ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    same, decoded, verified, responseDecoded, pq⟩ := shaped
  refine ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail ++ later,
    ?_, decoded, verified, responseDecoded, pq⟩
  rw [same]
  simp only [routingTranscript, List.append_assoc]

/-- On a shaped transcript the session-0 and owner-0 lookups read the first registration entries: Accept returned session 0 on the published bytes, Build of session 0 and Finish of owner 0 carry the same response, session 0 has parsed accept ordinal 0 and encapsulation key `key`, and the Beacon owner 0 is linked to session 0. -/
theorem shape_fields (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript : List Entry)
    (key : PqxdhKemIndCca.MlKem768PublicKey) (shaped : Shape crypto wire transcript key) :
    ∃ initBytes response, acceptOf transcript 0 = some initBytes ∧ buildOf transcript 0 = some response ∧
      finishOf transcript 0 = some response.serialized ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript 0 = some 0 ∧
      RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire)
        transcript 0 = some key ∧
      ownerSession wire transcript 0 = some 0 := by
  obtain ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    same, decoded, verified, responseDecoded, pq⟩ := shaped
  subst same
  obtain ⟨accepted, built, finished, ordinal, _count⟩ :=
    routing_transcript_fields wire pin initBytes application keyId response tail
  refine ⟨initBytes, response, accepted, built, finished, ordinal, ?_,
    routing_owner_session wire pin initBytes application keyId response tail responsePacket responseDecoded⟩
  rw [← pq]
  exact routing_encapsulation_key crypto wire pin initBytes application keyId response tail
    (RegistrationRootInput.candidate packet) identity keys (wire_init_candidate wire initBytes packet decoded) verified

/-- With a roster whose first KEM key is the shaped PQ key and whose first owner holds creation 0, the KEM linkage of either tested handle at session 0 is the zero coordinate. -/
theorem shape_link (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript : List Entry)
    (key : PqxdhKemIndCca.MlKem768PublicKey) (shaped : Shape crypto wire transcript key)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (keys : List PqxdhKemIndCca.MlKem768PublicKey) (handles : List Nat)
    (keyHead : keys[0]? = some key) (heldHead : handles[0]? = some 0) :
    link crypto wire transcript keys handles (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction) 0 =
      some ⟨0, 0, 0, 0⟩ := by
  obtain ⟨pin, initBytes, application, keyId, response, packet, identity, tuple, responsePacket, tail,
    same, decoded, verified, responseDecoded, pq⟩ := shaped
  subst same
  have actualKey := routing_encapsulation_key crypto wire pin initBytes application keyId response tail
    (RegistrationRootInput.candidate packet) identity tuple (wire_init_candidate wire initBytes packet decoded) verified
  rw [pq] at actualKey
  exact routing_link_zero crypto wire direction pin initBytes application keyId response tail keys handles key
    actualKey keyHead heldHead

/-- A shaped transcript with a matching roster head is an instance of the F-WP37 public routing facts. -/
theorem shape_routing (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript : List Entry)
    (key : PqxdhKemIndCca.MlKem768PublicKey) (shaped : Shape crypto wire transcript key) (roster : Roster)
    (keyHead : roster.keys[0]? = some key) (heldHead : roster.handles[0]? = some 0) :
    PublicRoutingFacts crypto wire transcript roster := by
  obtain ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    same, decoded, verified, responseDecoded, pq⟩ := shaped
  exact ⟨pin, initBytes, application, keyId, response, packet, identity, keys, responsePacket, tail,
    same, decoded, verified, responseDecoded, pq ▸ keyHead, heldHead⟩

/-- Appending later entries to a shaped transcript leaves every session-0 and owner-0 witness lookup unchanged: Finish input and Build response of owner and session 0, parsed accept ordinal and encapsulation key of session 0, the Beacon owner's session and the KEM linkage for any roster and handle. -/
theorem append_stable (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (transcript later : List Entry)
    (key : PqxdhKemIndCca.MlKem768PublicKey) (shaped : Shape crypto wire transcript key) :
    finishOf (transcript ++ later) 0 = finishOf transcript 0 ∧
      buildOf (transcript ++ later) 0 = buildOf transcript 0 ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire (transcript ++ later) 0 =
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript 0 ∧
      RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire)
          (transcript ++ later) 0 =
        RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire)
          transcript 0 ∧
      ownerSession wire (transcript ++ later) 0 = ownerSession wire transcript 0 ∧
      ∀ (keys : List PqxdhKemIndCca.MlKem768PublicKey) (handles : List Nat) (handle : PqxdhDeploymentInterface.Handle),
        link crypto wire (transcript ++ later) keys handles handle 0 = link crypto wire transcript keys handles handle 0 := by
  obtain ⟨_, _, accepted, built, finished, ordinal, encapsulated, session⟩ := shape_fields crypto wire transcript key shaped
  obtain ⟨_, _, accepted', built', finished', ordinal', encapsulated', session'⟩ :=
    shape_fields crypto wire (transcript ++ later) key (shape_append crypto wire transcript later key shaped)
  have sameBuild : buildOf (transcript ++ later) 0 = buildOf transcript 0 := by
    rw [buildOf, List.findSome?_append, ← buildOf, built, Option.some_or]
  refine ⟨?_, sameBuild, ordinal'.trans ordinal.symm, encapsulated'.trans encapsulated.symm, session'.trans session.symm, ?_⟩
  · rw [finishOf, List.findSome?_append, ← finishOf, finished, Option.some_or]
  · intro keys handles handle
    simp only [link, ordinal, ordinal', encapsulated, encapsulated']

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.Shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.Shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_link

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_routing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.shape_routing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.append_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptShape.append_stable
