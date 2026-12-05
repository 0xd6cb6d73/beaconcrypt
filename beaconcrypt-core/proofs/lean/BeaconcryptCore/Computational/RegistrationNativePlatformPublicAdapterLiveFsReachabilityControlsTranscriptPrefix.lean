-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryOwnerRoster
/-! The ledger of the honest four-call registration prefix of the record reachability fixture, computed callback by callback on the actual tagged control. Starting from a native state with no Beacon owner, no Server session and an empty replay table, every supported run of the public Create, Bundle, Accept and Build calls that ends with a Build response records exactly four ordinary entries in the complete ledger: Create returns owner handle 0, Bundle of owner 0 returns the published Init bytes, Accept of those bytes returns session handle 0, and Build of session 0 returns the response the client received. The Accept handle is the Server session count before the call, and the count is still zero because Create and Bundle keep the Server ownership fields. The same run decodes the published bytes to an Init packet whose identity and public key tuple pass the control's public accepted-key test, and the PQ key of that tuple is the KEM public key of the Beacon owner that Bundle published. Nothing here is a freshness, secrecy or probability claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeRawAdapter (TypedSpec resultOption)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary handler)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership (image)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "runFrom" => RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
  RegistrationNativePlatformSourceAccept.accept

/-- One ordinary callback of the complete-ledger frontend: the actual typed callback of the raw parser tree runs first, and the continuation starts from its native poststate with the full reply appended to the ledger. -/
theorem run_query (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (next : (Ordinary .P).Range selected → OracleComp (Ordinary .P) A) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger ((Ordinary .P).query selected >>= next) before previous = (do
      let reply ← ((simulateQ (implementation sharedTag hmac created owned)
        (RegistrationNativeRawAdapter.compile wire
          (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _))).run before).run previous
      runFrom sharedTag hmac created owned bounds
        (RegistrationNativeLedger.record ledger ⟨.inl (nativeCore selected), reply.1.1⟩)
        (next (RegistrationNativeInterface.project .P (.inl (nativeCore selected)) reply.1.1)) reply.1.2 reply.2) := by
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.query]
  simp only [simulateQ_map, StateT.run_map, bind_map_left]
  rfl

/-- A finished client records nothing more. -/
theorem run_pure (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (value : A) (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger (pure value) before previous = pure (((value, ledger), before), previous) := by
  unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
  simp only [simulateQ_pure, StateT.run_pure]

/-- A final ordinary callback returns its projected reply with the full reply appended to the ledger. -/
theorem run_last (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (selected : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (before : Native n) (previous : Unit) :
    runFrom sharedTag hmac created owned bounds ledger ((Ordinary .P).query selected) before previous = (do
      let reply ← ((simulateQ (implementation sharedTag hmac created owned)
        (RegistrationNativeRawAdapter.compile wire
          (RegistrationNativeInterface.Spec.query (nativeCore selected) : OracleComp RegistrationNativeInterface.Spec _))).run before).run previous
      pure (((RegistrationNativeInterface.project .P (.inl (nativeCore selected)) reply.1.1,
        RegistrationNativeLedger.record ledger ⟨.inl (nativeCore selected), reply.1.1⟩), reply.1.2), reply.2)) := by
  rw [← bind_pure ((Ordinary .P).query selected : OracleComp (Ordinary .P) _), run_query]
  simp only [run_pure]

/-- Mode-P projections of ordinary registration replies are the full replies. -/
private theorem project_create (edPin mlPin : Slice U8) (keyId : U64)
    (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.create edPin mlPin keyId)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.create edPin mlPin keyId)))) reply = reply := rfl

private theorem project_bundle (owner : Nat) (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.bundle owner)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.bundle owner)))) reply = reply := rfl

private theorem project_accept (raw : Slice U8) (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.accept raw)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.accept raw)))) reply = reply := rfl

private theorem project_build (session : Nat) (payload : Option (Slice U8))
    (reply : RegistrationNativeInterface.Spec.Range (nativeCore (.inr (.build session payload)))) :
    RegistrationNativeInterface.project .P (.inl (nativeCore (.inr (.build session payload)))) reply = reply := rfl

/-- A supported typed callback seen through a reply projection is a supported actual callback with that projected reply. -/
theorem mapped_support {R : Type} (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (query : TypedSpec.Domain) (project : TypedSpec.Range query → R)
    (before : Native n) (previous : Unit) (result : (R × Native n) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created owned)
      (project <$> (TypedSpec.query query : OracleComp TypedSpec _))).run before).run previous)) :
    ∃ typed, ((typed, result.1.2), result.2) ∈ support (((implementation sharedTag hmac created owned query).run before).run previous) ∧
      result.1.1 = project typed := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨⟨⟨typed, state⟩, platform⟩, member, rfl⟩ := supported
  exact ⟨typed, member, rfl⟩

private theorem ml_pin (bytes : Std.Array U8 1952#usize) :
    RegistrationNativeWire.parseMldsaPin (TranscriptAuthParts.absSlice bytes.to_slice) = some bytes := by
  unfold RegistrationNativeWire.parseMldsaPin
  have width : (TranscriptAuthParts.absSlice bytes.to_slice).length = 1952 := by
    simp only [TranscriptAuthParts.absSlice, List.length_map, Std.Array.to_slice]
    exact bytes.property
  rw [dite_eq_left width]
  congr 1
  apply Subtype.ext
  exact congrArg (fun value : Slice U8 => value.val) (AdapterPublicConcreteCodecs.input_roundtrip bytes.to_slice)

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- Public Create with the published pins is the typed Create callback. -/
theorem create_compile (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) :
    RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
      (nativeCore (.inr (.create edPin.to_slice mlPin.to_slice keyId))) : OracleComp RegistrationNativeInterface.Spec _) =
      resultOption <$> (TypedSpec.query (.inr (.create edPin mlPin keyId)) : OracleComp TypedSpec _) := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
    RegistrationNativePlatformPublicAdapterPinArrays.pin, ml_pin]

/-- Public Bundle is the typed Bundle callback. -/
theorem bundle_compile (owner : Nat) :
    RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
      (nativeCore (.inr (.bundle owner))) : OracleComp RegistrationNativeInterface.Spec _) =
      resultOption <$> (TypedSpec.query (.inr (.bundle owner)) : OracleComp TypedSpec _) := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter]

private theorem message_size : CborSizing.maxMessageSize ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  | inr bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]

private theorem one_fits : ([0xff] : Pqxdh.Bytes).length ≤ Usize.max :=
  (by decide : ([0xff] : Pqxdh.Bytes).length ≤ CborSizing.maxMessageSize).trans message_size

private theorem application_default :
    RegistrationNativeRawAdapter.application none = some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload := by
  unfold RegistrationNativeRawAdapter.application
  simp only [Option.getD_none]
  rw [dite_eq_left one_fits]
  rfl

/-- Public Build with no payload is the typed Build callback on the source default application. -/
theorem build_compile (session : Nat) :
    RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
      (nativeCore (.inr (.build session none))) : OracleComp RegistrationNativeInterface.Spec _) =
      RegistrationNativeRawAdapter.responseOption <$> (TypedSpec.query
        (.inr (.build session (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload))) :
          OracleComp TypedSpec _) := by
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter, Option.map_none]
  rw [application_default]

/-- Public Accept of decodable bytes is the typed Accept callback on the decoded packet. -/
theorem accept_compile (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max) (packet : registration.InitPacket)
    (parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet) :
    RegistrationNativeRawAdapter.compile wire (RegistrationNativeInterface.Spec.query
      (nativeCore (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) :
        OracleComp RegistrationNativeInterface.Spec _) =
      resultOption <$> (TypedSpec.query (.inr (.accept packet)) : OracleComp TypedSpec _) := by
  have read : RegistrationNativeWire.readInit wire raw = some packet := parsed
  simp only [RegistrationNativeRawAdapter.compile, simulateQ_spec_query, nativeCore,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeRawAdapter.adapter,
    plaintext_bytes, read]

/-- Every actual typed callback of the tagged control keeps all earlier Beacon owners' immutable metadata (KEM handle and KEM public key) at their indices. -/
theorem roster_step (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (query : TypedSpec.Domain) (before after : Native n)
    (previous next : Unit) (reply : TypedSpec.Range query)
    (supported : ((reply, after), next) ∈ support (((implementation sharedTag hmac created owned query).run before).run previous)) :
    RegistrationNativeOwnerRoster.Prefix before.beacons after.beacons := by
  unfold implementation at supported
  exact RegistrationNativePlatformOrdinaryOwnerRoster.handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ query before after previous next reply
    supported

/-- The owner-metadata prefix relation composes. -/
theorem roster_trans (first middle last : RegistrationNativeBeaconFrontend.State control)
    (early : RegistrationNativeOwnerRoster.Prefix first middle) (late : RegistrationNativeOwnerRoster.Prefix middle last) :
    RegistrationNativeOwnerRoster.Prefix first last := by
  obtain ⟨tail, same⟩ := early
  obtain ⟨more, next⟩ := late
  exact ⟨tail ++ more, by rw [next, same, List.append_assoc]⟩

section Bundle
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup checks representation)
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "reservePackets" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- A successful actual Bundle publishes the KEM public key stored by the Beacon owner it serialized, as the PQ key of the decoded tuple. -/
theorem bundle_owner_key (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (index : Nat) (before after : Native n) (previous next : Unit)
    (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), after), next) ∈ support
      (((implementation sharedTag hmac created owned (.inr (.bundle index))).run before).run previous))
    (packet : registration.InitPacket) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (tuple : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys) :
    ∃ owner, before.beacons[index]? = some owner ∧ keys.pqKey = owner.kemPublic := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle] at supported
  change ((.ok (some raw), after), next) ∈ support
    (((RegistrationNativePlatformExperiment.bundle coins (setup hmac) checks (representation hmac) created control writer index).run
      before).run previous) at supported
  obtain ⟨owner, scalar, found, published⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple.bundle
    coins (setup hmac) checks (representation hmac) created reservePackets index before after previous next raw supported
  have candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativePlatformConcreteSource.wire) raw =
      some (RegistrationRootInput.candidate packet) := by
    have read : RegistrationNativeWire.readInit RegistrationNativePlatformConcreteSource.wire raw = some packet := decoded
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, read, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some, tuple] at published
  exact ⟨owner, found, congrArg PqxdhEd25519EufCma.Phase1KeyTuple.pqKey (Option.some.inj published)⟩

end Bundle

/-- The honest four-call registration prefix from a cold native state (no Beacon owner, no Server session, empty replay table) that ends with a Build response records exactly Create returning owner 0, Bundle of owner 0 returning the published bytes, Accept of those bytes returning session handle 0 and Build of session 0 returning that response. The bytes decode to an Init packet that passes the control's public accepted-key test, and its PQ key is the KEM public key of Beacon owner 0 at the end of the prefix. -/
theorem prefix_ledger (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native n) (owners : before.beacons = []) (sessions : before.server.sessions = [])
    (consumed : before.server.consumed = [])
    (result : ((Option Response × Ledger) × Native n) × Unit)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds RegistrationNativeLedger.empty
      (prefixClient edPin mlPin keyId) before ()))
    (response : Response) (built : result.1.1.1 = some response) :
    ∃ raw packet identity keys,
      result.1.1.2.ledger.transcript =
        [⟨.inl (.inr (.create (TranscriptAuthParts.absSlice edPin.to_slice) keyId)), some 0⟩,
         ⟨.inl (.inr (.bundle 0)), some raw⟩,
         ⟨.inl (.inr (.accept raw)), some 0⟩,
         ⟨.inl (.inr (.build 0 none)), some response⟩] ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      PqxdhDeploymentTranscript.acceptedKeys (taggedSetup sharedTag hmac).source.crypto
        (RegistrationRootInput.candidate packet) = some (identity, keys) ∧
      ∃ owner, result.1.2.beacons[0]? = some owner ∧ keys.pqKey = owner.kemPublic := by
  unfold prefixClient at supported
  rw [run_query] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨createdStep, createCall, afterCreate⟩ := supported
  rw [create_compile] at createCall
  obtain ⟨createTyped, createActual, createReply⟩ :=
    mapped_support sharedTag hmac created owned _ _ before () createdStep createCall
  obtain ⟨owner, createdValue, present, fresh, _binding, _publicKey, createImage⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created owned
      edPin mlPin keyId before () _ createActual
  simp only [owners, List.length_nil] at createdValue present
  simp only [createdValue, resultOption] at createReply
  rw [createReply] at afterCreate
  simp only [project_create] at afterCreate
  rw [run_query] at afterCreate
  simp only [mem_support_bind_iff] at afterCreate
  obtain ⟨bundleStep, bundleCall, afterBundle⟩ := afterCreate
  rw [bundle_compile] at bundleCall
  obtain ⟨bundleTyped, bundleActual, bundleReply⟩ :=
    mapped_support sharedTag hmac created owned _ _ createdStep.1.2 createdStep.2 bundleStep bundleCall
  obtain ⟨⟨raw, rawReply⟩, bundleImage⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle sharedTag hmac created owned
      0 owner createdStep.1.2 present fresh createdStep.2 _ bundleActual
  have rawValue : bundleTyped = .ok (some raw) := rawReply
  rw [rawValue] at bundleActual
  obtain ⟨packet, identity, keys, decoded, identityRead, tupleRead, _length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published sharedTag hmac created owned
      0 createdStep.1.2 bundleStep.1.2 createdStep.2 bundleStep.2 raw bundleActual
  simp only [rawValue, resultOption] at bundleReply
  rw [bundleReply] at afterBundle
  simp only [project_bundle] at afterBundle
  by_cases fits : raw.length ≤ Usize.max
  · rw [dite_eq_left fits, run_query] at afterBundle
    simp only [mem_support_bind_iff] at afterBundle
    obtain ⟨acceptStep, acceptCall, afterAccept⟩ := afterBundle
    rw [accept_compile raw fits packet decoded] at acceptCall
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at acceptCall
    obtain ⟨⟨⟨acceptTyped, acceptState⟩, acceptPlatform⟩, acceptActual, rfl⟩ := acceptCall
    have kept := bundleImage.trans createImage
    have consumedNow : bundleStep.1.2.server.consumed = [] :=
      (congrArg (fun fields => fields.2.2.1) kept).trans consumed
    have sessionsNow : bundleStep.1.2.server.sessions = [] :=
      (congrArg (fun fields => fields.2.2.2) kept).trans sessions
    have acceptValue := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccept.configured sharedTag hmac
      created owned packet identity keys identityRead tupleRead bundleStep.1.2 consumedNow bundleStep.2 _ acceptActual
    simp only [sessionsNow, List.length_nil] at acceptValue
    rw [acceptValue] at afterAccept
    simp only [project_accept, resultOption] at afterAccept
    rw [run_last] at afterAccept
    simp only [mem_support_bind_iff, mem_support_pure_iff] at afterAccept
    obtain ⟨buildStep, buildCall, rfl⟩ := afterAccept
    have builtReply : buildStep.1.1 = some response := built
    obtain ⟨published, publishedAt, publishedKey⟩ := bundle_owner_key sharedTag hmac created owned 0 createdStep.1.2 bundleStep.1.2
      createdStep.2 bundleStep.2 raw bundleActual packet keys decoded tupleRead
    have bundleKeeps := roster_step sharedTag hmac created owned _ createdStep.1.2 bundleStep.1.2 createdStep.2 bundleStep.2 _
      bundleActual
    have acceptKeeps := roster_step sharedTag hmac created owned _ bundleStep.1.2 acceptState bundleStep.2 acceptPlatform _
      acceptActual
    rw [build_compile] at buildCall
    obtain ⟨buildTyped, buildActual, _buildReply⟩ := mapped_support sharedTag hmac created owned _ _ acceptState acceptPlatform
      buildStep buildCall
    have buildKeeps := roster_step sharedTag hmac created owned _ acceptState buildStep.1.2 acceptPlatform buildStep.2 _
      buildActual
    obtain ⟨current, currentAt, sameMeta⟩ := RegistrationNativeOwnerRoster.lookup createdStep.1.2.beacons buildStep.1.2.beacons
      (roster_trans _ _ _ bundleKeeps (roster_trans _ _ _ acceptKeeps buildKeeps))
      0 published publishedAt
    refine ⟨raw, packet, identity, keys, ?_, decoded,
      RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.accepted_keys packet identity keys
        identityRead tupleRead, current, currentAt,
      publishedKey.trans (congrArg RegistrationNativeBeaconFrontend.Owner.kemPublic sameMeta).symm⟩
    simp [RegistrationNativeLedger.record, RegistrationNativeLedger.empty, PqxdhDeploymentSecrecy.Ledger.empty, nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeInterface.Entry.erase,
      RegistrationNativeInterface.eraseCommand, builtReply]
  · rw [dite_eq_right fits, run_pure] at afterBundle
    simp only [mem_support_pure_iff] at afterBundle
    subst afterBundle
    cases built

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_last

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.mapped_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.mapped_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.create_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.create_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.bundle_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.bundle_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.build_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.build_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.accept_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.accept_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.roster_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.roster_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.roster_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.roster_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.bundle_owner_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.bundle_owner_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.prefix_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.prefix_ledger
