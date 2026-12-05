-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness
/-! Public knowledge is assembled from literal public high-call receipts, never from private low operands or source snapshots. Raw public bytes and their parsed public wire fields contribute every contiguous32-byte value; opaque KEM ciphertexts remain explicit. Inputs are available at the opening count and outputs at the closing count. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value)
open RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness (Timed all earlier)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeTrace (Receipt)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Spec (source := source) (KemSK := KemSK)

/-- Finite exact-width windows include every actual contiguous known subfield, regardless of alignment or parser labels. -/
def windows (width : Nat) (bytes : Pqxdh.Bytes) : List (List.Vector UInt8 width) :=
  (List.range bytes.length).filterMap (fun index =>
    PqxdhEd25519EufCma.vectorOfLength? width ((bytes.drop index).take width))

def material (value : List.Vector UInt8 44) : RatchetMaterial :=
  ⟨⟨⟨(value.toList.take 32).map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by simp⟩⟩,
    ⟨⟨(value.toList.drop 32).map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by simp⟩⟩⟩

/-- All relevant concrete source operand widths remain explicit: keys/scalars32, key+nonce44, whole root input192 and opaque ciphertext1088. -/
def words (bytes : Pqxdh.Bytes) : List (Value source KemSK) :=
  (windows 32 bytes).map (fun word => Value.bytes ⟨PqxdhRootTableInitialization.rootArray word⟩) ++
    (windows 44 bytes).map (fun word => Value.material (material word)) ++
    (windows 192 bytes).map (fun word => Value.input
      ⟨⟨word.toList.map BeaconcryptCore.Refinement.ProtocolComposition.concreteByte, by simp⟩⟩) ++
    (windows 1088 bytes).map Value.ciphertext

def decodedInit (packet : registration.InitPacket) : List Pqxdh.Bytes :=
  [absBytes packet.identity_key, absBytes packet.pre_key, absBytes packet.one_time_key,
    absBytes packet.pq_key]

def decodedResponse (packet : registration.ResponsePacket) : List Pqxdh.Bytes :=
  [absBytes packet.public.identity_key, absBytes packet.public.ephemeral_key,
    absBytes packet.public.kem_cipher_text, TranscriptAuthParts.absSlice packet.application,
    absBytes packet.signature]

noncomputable def fromBytes (wire : RegistrationNativeWire.Wire) (bytes : Pqxdh.Bytes) : List (Value source KemSK) :=
  words bytes ++
    (RegistrationNativeWire.readInit wire bytes).toList.flatMap (fun packet => (decodedInit packet).flatMap words) ++
    (RegistrationNativeWire.readResponse wire bytes).toList.flatMap (fun packet =>
      Value.ciphertext (PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text) :: (decodedResponse packet).flatMap words)

def ordinaryInputs : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain → List Pqxdh.Bytes
  | .inl _ => []
  | .inr (.create edPin mlPin _) => [TranscriptAuthParts.absSlice edPin, TranscriptAuthParts.absSlice mlPin]
  | .inr (.bundle _) => []
  | .inr (.accept raw) => [TranscriptAuthParts.absSlice raw]
  | .inr (.build _ payload) => payload.toList.map TranscriptAuthParts.absSlice
  | .inr (.finish _ raw) => [TranscriptAuthParts.absSlice raw]
  | .inr (.hmac key message) => [key.toList, message]
  | .inr (.hash bytes) => [bytes]
  | .inr (.serverSend _ plaintext) => [TranscriptAuthParts.absSlice plaintext]
  | .inr (.serverRaw raw) => [TranscriptAuthParts.absSlice raw]
  | .inr (.beaconSend _ plaintext) => [TranscriptAuthParts.absSlice plaintext]
  | .inr (.beaconRaw _ raw) => [TranscriptAuthParts.absSlice raw]

def inputs : (Spec (source := source) (KemSK := KemSK)).Domain → List Pqxdh.Bytes
  | .inl (.inl (.inl query)) => ordinaryInputs query
  | .inl (.inl (.inr (.build _ left right))) => [TranscriptAuthParts.absSlice left, TranscriptAuthParts.absSlice right]
  | .inl (.inr (.test _ left right)) => [TranscriptAuthParts.absSlice left, TranscriptAuthParts.absSlice right]
  | .inl (.inr (.fresh _ _)) => []
  | .inr _ => []

/-- The complete public integer byte representation includes a direct public uniform draw; internal fresh-message draws never occur in this high receipt tape. -/
def number (value : Nat) : Pqxdh.Bytes :=
  (List.range (max 1088 (value.log2 / 8 + 1))).map (fun index => UInt8.ofNat (value / 256 ^ index % 256))

def ordinaryOutputs : (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) →
    RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query → List Pqxdh.Bytes
  | .inl _, reply => [number reply.val, (number reply.val).reverse]
  | .inr (.create _ _ _), _ => []
  | .inr (.bundle _), reply => reply.toList
  | .inr (.accept _), _ => []
  | .inr (.build _ _), reply => reply.toList.map (·.serialized)
  | .inr (.finish _ _), _ => []
  | .inr (.hmac _ _), reply => [reply.toList]
  | .inr (.hash _), reply => [reply.toList]
  | .inr (.serverSend _ _), reply => reply.toList.map (·.ciphertext)
  | .inr (.serverRaw _), _ => []
  | .inr (.beaconSend _ _), reply => reply.toList.map (·.ciphertext)
  | .inr (.beaconRaw _ _), _ => []

def outputs : (query : (Spec (source := source) (KemSK := KemSK)).Domain) →
    (Spec (source := source) (KemSK := KemSK)).Range query → List Pqxdh.Bytes
  | .inl (.inl (.inl query)), reply => ordinaryOutputs query reply
  | .inl (.inl (.inr (.build _ _ _))), reply => reply.toList.map (·.serialized)
  | .inl (.inr _), reply => reply.toList.map (·.ciphertext)
  | .inr _, _ => []

noncomputable def receipt (wire : RegistrationNativeWire.Wire) (observed : Receipt source KemSK) : List (Timed (Value source KemSK)) :=
  ((inputs observed.entry.query).flatMap (fromBytes wire)).map (Timed.mk observed.opened) ++
    ((outputs observed.entry.query observed.entry.reply).flatMap (fromBytes wire)).map (Timed.mk observed.closed)

noncomputable def history (wire : RegistrationNativeWire.Wire) (observed : List (Receipt source KemSK)) : List (Timed (Value source KemSK)) :=
  observed.flatMap (receipt wire)

/-- Later public replies add knowledge while retaining every earlier public fact and its actual availability time. -/
theorem history_append (wire : RegistrationNativeWire.Wire) (first later : List (Receipt source KemSK)) :
    history wire (first ++ later) = history wire first ++ history wire later := List.flatMap_append

/-- Every selected public input is timed before the actual call, without substituting an internal selected operand. -/
theorem input_present (wire : RegistrationNativeWire.Wire) (observed : Receipt source KemSK)
    (bytes : Pqxdh.Bytes) (given : bytes ∈ inputs observed.entry.query) (value : Value source KemSK)
    (normalized : value ∈ fromBytes wire bytes) :
    (⟨observed.opened, value⟩ : Timed _) ∈ receipt wire observed := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨value, List.mem_flatMap.mpr ⟨bytes, given, normalized⟩, rfl⟩)

/-- A public result enters knowledge only at that same call's actual closing count. -/
theorem output_present (wire : RegistrationNativeWire.Wire) (observed : Receipt source KemSK)
    (bytes : Pqxdh.Bytes) (given : bytes ∈ outputs observed.entry.query observed.entry.reply) (value : Value source KemSK)
    (normalized : value ∈ fromBytes wire bytes) :
    (⟨observed.closed, value⟩ : Timed _) ∈ receipt wire observed := by
  exact List.mem_append_right _ (List.mem_map.mpr ⟨value, List.mem_flatMap.mpr ⟨bytes, given, normalized⟩, rfl⟩)

/-- Secret byte buffers are normalized literally, including nonaligned aliases spanning components or the material key/nonce boundary. Opaque secret objects remain in the separately retained read atoms. -/
def readBytes : Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) → List Pqxdh.Bytes
  | some (.identity seed) | some (.dh seed) => [seed.toList]
  | some (.chain value) => [absBytes value.bytes]
  | some (.material value) => [absBytes value.key.bytes ++ absBytes value.nonce.bytes]
  | some (.rootInput value) => [absBytes value.bytes]
  | _ => []

noncomputable def readFacts (observed : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)) :
    List (Timed (Value source KemSK)) :=
  observed.flatMap (fun item => ((readBytes item.reply).flatMap words).map (Timed.mk item.sourceOrdinal))

noncomputable def startup (exposed : RegistrationNativeExperiment.Public) : List (Timed (Value source KemSK)) :=
  [⟨0, Value.bytes ⟨Std.Array.repeat 32#usize 0#u8⟩⟩,
    ⟨0, Value.bytes ⟨Std.Array.repeat 32#usize 255#u8⟩⟩] ++
  ([exposed.identity.ed25519.toList, exposed.identity.convertedX25519.toList, absBytes exposed.mldsaPublic].flatMap words).map (Timed.mk 0)

/-- Every exact public window has an occurrence witness in the original public buffer; there is no disjoint-field assumption. -/
theorem window_present (width : Nat) (bytes : Pqxdh.Bytes) (index : Nat) (inside : index < bytes.length)
    (word : List.Vector UInt8 width) (same : PqxdhEd25519EufCma.vectorOfLength? width ((bytes.drop index).take width) = some word) :
    word ∈ windows width bytes :=
  List.mem_filterMap.mpr ⟨index, List.mem_range.mpr inside, same⟩

/-- Actual historical read buffers remain known after their source field is erased or overwritten. -/
theorem readFacts_append (first later : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK)) :
    readFacts (first ++ later) = readFacts first ++ readFacts later := List.flatMap_append

/-- Finish's private application output is not a public fact, on success or rejection. -/
theorem finish_private (owner : Nat) (raw : Slice U8) (reply : Bool) :
    ordinaryOutputs (.inr (.finish owner raw)) reply = [] := rfl

/-- The initial public operands contain both alternatives and do not inspect the hidden selection or a frozen source snapshot. -/
theorem challenge_inputs (session : Nat) (left right : Slice U8) :
    inputs (source := source) (KemSK := KemSK) (.inl (.inl (.inr (.build session left right)))) =
      [TranscriptAuthParts.absSlice left, TranscriptAuthParts.absSlice right] := rfl

/-- Fresh-message input facts contain no sampled plaintext, including internal delegated coin replies. -/
theorem fresh_inputs (handle : PqxdhDeploymentInterface.Handle) (length : Nat) :
    inputs (source := source) (KemSK := KemSK) (.inl (.inr (.fresh handle length))) = [] := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.history_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.history_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.input_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.input_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.output_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.output_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.window_present' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.window_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.readFacts_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.readFacts_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.finish_private' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.finish_private

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.challenge_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.challenge_inputs

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.fresh_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeFacts.fresh_inputs
