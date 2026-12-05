-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRootedRegistration
/-! Exact original INNER transcript routing after the actual five registration commands, retaining any later entries. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhDeploymentInterface (Entry)
open PqxdhDeploymentTranscript
open RegistrationNativePlatformPublicAdapterLiveFsWitness (ownerSession)

/-- The literal successful original five-command registration prefix, followed by the unchanged later inner transcript. -/
def routingTranscript (pin initBytes application : Pqxdh.Bytes) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (tail : List Entry) : List Entry :=
  [⟨.inl (.inr (.create pin keyId)), some 0⟩,
   ⟨.inl (.inr (.bundle 0)), some initBytes⟩,
   ⟨.inl (.inr (.accept initBytes)), some 0⟩,
   ⟨.inl (.inr (.build 0 none)), some response⟩,
   ⟨.inl (.inr (.finish 0 response.serialized)), some application⟩] ++ tail

/-- First successful public lookups retain the SAME actual accept bytes, Build response and Finish input under every later suffix. -/
theorem routing_transcript_fields (wire : RegistrationNativeWire.Wire)
    (pin initBytes application : Pqxdh.Bytes) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (tail : List Entry) :
    acceptOf (routingTranscript pin initBytes application keyId response tail) 0 = some initBytes ∧
    buildOf (routingTranscript pin initBytes application keyId response tail) 0 = some response ∧
    finishOf (routingTranscript pin initBytes application keyId response tail) 0 = some response.serialized ∧
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
      (routingTranscript pin initBytes application keyId response tail) 0 = some 0 ∧
    acceptCount (routingTranscript pin initBytes application keyId response tail) = Nat.succ (acceptCount tail) := by
  simp [routingTranscript, acceptOf, buildOf, finishOf,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.returns,
    RegistrationNativePlatformPublicAdapterTargetCoordinates.parses, acceptCount]

/-- The original Beacon-session search selects zero from the SAME parsed response used by Build and Finish, without examining or restricting later transcript entries. -/
theorem routing_owner_session (wire : RegistrationNativeWire.Wire)
    (pin initBytes application : Pqxdh.Bytes) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (tail : List Entry)
    (packet : registration.ResponsePacket)
    (decoded : RegistrationNativeWire.readResponse wire response.serialized = some packet) :
    ownerSession wire (routingTranscript pin initBytes application keyId response tail) 0 = some 0 := by
  obtain ⟨_accept, built, finished, _ordinal, count⟩ :=
    routing_transcript_fields wire pin initBytes application keyId response tail
  simp [ownerSession, finished, built, RegistrationNativeWire.ledgerCodec, decoded,
    count, List.range_succ_eq_map, Option.bind_eq_bind]

/-- The actual verified source key tuple fixes the encapsulation key of the same first accepted bytes. -/
theorem routing_encapsulation_key (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (pin initBytes application : Pqxdh.Bytes) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (tail : List Entry)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (parsed : candidateOf (RegistrationNativeWire.ledgerCodec wire) initBytes = some candidate)
    (verified : acceptedKeys crypto candidate = some (identity, keys)) :
    RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
      (RegistrationNativeWire.ledgerCodec wire) (routingTranscript pin initBytes application keyId response tail) 0 =
      some keys.pqKey := by
  have accepted := (routing_transcript_fields wire pin initBytes application keyId response tail).1
  simp [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey, accepted, parsed,
    verified, Option.bind_eq_bind]

private theorem findIdx_head {A : Type} [DecidableEq A] (xs : List A) (value : A)
    (head : xs[0]? = some value) : xs.findIdx? (fun actual => decide (actual = value)) = some 0 := by
  cases xs with
  | nil => simp at head
  | cons first rest =>
    have same : first = value := by simpa using head
    subst first
    apply List.findIdx?_eq_some_iff_getElem.mpr
    exact ⟨by simp, by simp, by intro j small; omega⟩

/-- Earliest-key and actual owner-handle routing select the original zero coordinates; no global key uniqueness or restriction on later entries is assumed. -/
theorem routing_link_zero (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (pin initBytes application : Pqxdh.Bytes) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (tail : List Entry)
    (keys : List PqxdhKemIndCca.MlKem768PublicKey) (handles : List Nat)
    (key : PqxdhKemIndCca.MlKem768PublicKey)
    (actualKey : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
      (RegistrationNativeWire.ledgerCodec wire) (routingTranscript pin initBytes application keyId response tail) 0 = some key)
    (keyHead : keys[0]? = some key) (heldHead : handles[0]? = some 0) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.link crypto wire
      (routingTranscript pin initBytes application keyId response tail) keys handles
      (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle direction) 0 = some ⟨0, 0, 0, 0⟩ := by
  have ordinal := (routing_transcript_fields wire pin initBytes application keyId response tail).2.2.2.1
  have firstKey := findIdx_head keys key keyHead
  have firstHandle := findIdx_head handles 0 heldHead
  cases direction <;>
    simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.link, ordinal, actualKey, firstKey,
      firstHandle, heldHead, RegistrationNativePlatformPublicAdapterRecordReachabilityTest.testHandle, Option.bind_eq_bind]

section ActualLedger
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Every actual ordinary callback appends the SAME erased public entry to the INNER original transcript. -/
theorem ordinary_after_inner_transcript
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (reply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command))
    (observed : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle source KemSK) :
    (ordinaryAfterH command reply observed before client).ledger.ledger.transcript =
      client.ledger.ledger.transcript ++
        [(⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), reply⟩ :
          RegistrationNativeInterface.Entry).erase] := rfl

/-- The five SAME actual ordinary-after equations yield the literal original INNER registration prefix. The extra ML pin remains in the outer native transcript and is erased only by the original Entry.erase. -/
theorem ordinary_five_routing_transcript
    (edPin mlPin initRaw responseRaw : Slice U8) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (application : Pqxdh.Bytes)
    (finishObserved : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (before0 before1 before2 before3 before4 :
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (client0 client1 client2 client3 client4 client5 :
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle source KemSK)
    (empty : client0.ledger.ledger.transcript = [])
    (sameResponse : TranscriptAuthParts.absSlice responseRaw = response.serialized)
    (created : client1 = ordinaryAfterH (.create edPin mlPin keyId) (some 0) [] before0 client0)
    (bundled : client2 = ordinaryAfterH (.bundle 0) (some (TranscriptAuthParts.absSlice initRaw)) [] before1 client1)
    (accepted : client3 = ordinaryAfterH (.accept initRaw) (some 0) [some .root] before2 client2)
    (built : client4 = ordinaryAfterH (.build 0 none) (some response) [] before3 client3)
    (finished : client5 = ordinaryAfterH (.finish 0 responseRaw) (some application) finishObserved before4 client4) :
    client5.ledger.ledger.transcript =
      routingTranscript (TranscriptAuthParts.absSlice edPin) (TranscriptAuthParts.absSlice initRaw)
        application keyId response [] := by
  rw [finished, built, accepted, bundled, created]
  simp [ordinaryAfterH, RegistrationNativeLedger.record, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeInterface.Entry.erase,
    RegistrationNativeInterface.eraseCommand, empty, sameResponse, routingTranscript]

/-- Every later actual ordinary ledger append retains the first registration prefix, including arbitrary later successful accepts. -/
theorem ordinary_after_routing_prefix
    (pin initBytes application : Pqxdh.Bytes) (keyId : U64)
    (response : PqxdhServerRegistrationPublication.Response) (tail : List Entry)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (reply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command))
    (observed : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle))
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle source KemSK)
    (prior : client.ledger.ledger.transcript = routingTranscript pin initBytes application keyId response tail) :
    (ordinaryAfterH command reply observed before client).ledger.ledger.transcript =
      routingTranscript pin initBytes application keyId response
        (tail ++ [(⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command)), reply⟩ :
          RegistrationNativeInterface.Entry).erase]) := by
  rw [ordinary_after_inner_transcript, prior]
  simp only [routingTranscript, List.append_assoc]

end ActualLedger

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routingTranscript' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routingTranscript
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_transcript_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_transcript_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_owner_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_owner_session
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_encapsulation_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_encapsulation_key
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_link_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.routing_link_zero
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_after_inner_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_after_inner_transcript
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_five_routing_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_five_routing_transcript
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_after_routing_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_after_routing_prefix
