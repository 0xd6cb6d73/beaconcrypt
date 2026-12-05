-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceRows
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleMetadata
/-! The registration schedule, the original pre-Build event and the decoded witness of the run-level positive control (F-WP47b, handoff items P1 and P2).

The positive client has no early read, so its run on the endpoint's maintained clock model is Create on the start state, Bundle of owner 0, Accept of the bundle bytes, the challenge on session 0 and the tail (Finish and the late read); `schedule` states that run with every intermediate model state and callback kept. Each public registration callback appends exactly its command and projected reply to the private trace's public transcript and keeps the selected challenge, the frozen carrier and the dispatch clock; the start transcript is empty, so right before the challenge the transcript is the three successful entries Create, Bundle and Accept.

On every supported run of the positive client on the endpoint's maintained clock model, the final private trace satisfies the original pre-Build event J and the endpoint's deterministic decoder returns a witness on the final state. J: the challenge selected session 0 with the transcript of the three successful registration entries, and the frozen source objects hold session 0's Server token (token presence is the native session slot's presence, accepted `source_presence`); the accepted lane-I lemma `public_J` gives the public part from the Bundle bytes' Init packet, identity and key tuple. Decoder: the selected literal Build opening at the clock's ordinal is on session 0, the transcript parses Accept ordinal 0, the encapsulation key of session 0 is the PQ key published by the Bundle, which is the KEM public key of the pending Beacon 0 (the accepted native tuple and metadata receipts follow it from Create through Bundle and Accept), and pool row 0 of the frozen carrier holds that Beacon's generated key, so the smallest matching creation index is 0 and it is below the owner count one. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (material platform allocator ed credential)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (cryptography localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalCrypto originalLocal originalGenerators)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (beaconStandard serverStandard objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsFixture (fixtureTag fixtureHmac)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture (Packet Ready controlBudget)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveModel (State start modelRun)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix (nativeOf Created Bundled Registered)
open RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun (Pending Tail query_bind pure_run)
attribute [local instance] material platform allocator ed sealing originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback beaconStandard serverStandard

private noncomputable abbrev cryptoI : PublicWrapperPlatform.CryptoOperations := cryptography fixtureHmac
private noncomputable abbrev localI : PublicWrapperPlatform.LocalOperations := localOperations fixtureHmac
private noncomputable abbrev originalCryptoI :
    AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto fixtureHmac
private noncomputable abbrev originalLocalI :
    AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal fixtureHmac
attribute [local instance] cryptoI localI originalCryptoI originalLocalI
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept

local notation "controlConfiguration" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlConfiguration.configuration
local notation "handler" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler (controlConfiguration fixtureHmac)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "logged" => RegistrationNativePlatformPublicAdapterLoggedJoint.handler (controlConfiguration fixtureHmac)
local notation "app" => RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "reservePackets" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets

variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source

/-- One public registration callback on the clock model: the transcript gains exactly its command and projected reply, the selected challenge, frozen carrier and dispatch clock stay, the read history only ticks, and the new carrier is the poststate of one supported logged callback. -/
theorem ordinary_trace (ready : Ready (n := n)) (bit : Bool) (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (before : State ready)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
      (source := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) (KemSK := Unit)).Range
        (.inl (.inl (.inr command))) × State ready)
    (called : result ∈ support ((handler ready.initial.created ready.initial.credential bit (.inl (.inl (.inr command)))).run before)) :
    result.2.1.1.2.1.transcript = before.1.1.2.1.transcript ++ [⟨.inl (.inr command), result.1⟩] ∧
      result.2.1.1.2.1.selected = before.1.1.2.1.selected ∧ result.2.1.1.2.2 = before.1.1.2.2 ∧ result.2.2 = before.2 ∧
      result.2.1.2.1 = RegistrationNativePlatformPublicAdapterLiveDisclosure.tick before.1.2.1 ∧
      ∃ actual, actual ∈ support ((logged ready.initial.created ready.initial.credential (.inl (.inr command))).run before.1.1.1) ∧
        result.2.1.1.1 = actual.2 := by
  obtain ⟨actual, supported, rfl⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit command before _ called
  exact ⟨rfl, rfl, rfl, rfl, rfl, actual, supported, rfl⟩

/-- The positive client's run on the clock model, for every actual startup, with every registration state and callback kept: Create returns owner 0, Bundle returns bytes that parse, Accept returns session 0, then the challenge on session 0 and the tail. -/
theorem schedule (late : Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (bit : Bool) (packet : Packet (n := n))
    (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready) (result : Bool × State ready)
    (supported : result ∈ support (modelRun
      (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client (fun _ => none) late)
      bit packet ready returned)) :
    ready.initial.credential = credential ∧
    ∃ (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (raw : Pqxdh.Bytes)
      (fits : raw.length ≤ Usize.max) (made bundled accepted : State ready)
      (challenged : Option PqxdhServerRegistrationPublication.Response × State ready),
      ((some 0, made) : Option Nat × State ready) ∈ support ((handler ready.initial.created ready.initial.credential bit
        (.inl (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId))))).run (start packet ready returned)) ∧
      Created made ∧ (nativeOf made).beacons.length ≤ 1 ∧
      ((some raw, bundled) : Option Pqxdh.Bytes × State ready) ∈ support ((handler ready.initial.created ready.initial.credential bit
        (.inl (.inl (.inr (.bundle 0))))).run made) ∧
      Bundled bundled raw ∧ Pending bundled ∧
      ((some 0, accepted) : Option Nat × State ready) ∈ support ((handler ready.initial.created ready.initial.credential bit
        (.inl (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))))).run bundled) ∧
      Registered accepted ∧ Pending accepted ∧
      challenged ∈ support ((handler ready.initial.created ready.initial.credential bit (.inl (.inr (.build 0 app app)))).run accepted) ∧
      Tail ready bit late challenged.1 challenged.2 result.2 := by
  obtain ⟨owned, begun⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.start_facts packet ready returned
  refine ⟨owned, ?_⟩
  change result ∈ support ((simulateQ (handler ready.initial.created ready.initial.credential bit)
      (RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client (fun _ => none) late ready.initial.public)).run
      (start packet ready returned)) at supported
  unfold RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.client at supported
  generalize (RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array 32#usize
    ready.initial.public.identity.ed25519) = edPin at supported
  obtain ⟨⟨createValue, createState⟩, createCall, supported⟩ := query_bind (supported := supported)
  obtain ⟨createReply, made⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.create_reg
    ready bit _ begun _ _ _ _ createCall
  have single := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.create_owners
    ready bit _ begun _ _ _ _ createCall
  simp only at createReply
  subst createReply
  simp only at supported
  obtain ⟨⟨bundleValue, bundleState⟩, bundleCall, supported⟩ := query_bind (supported := supported)
  obtain ⟨raw, bundleReply, bundled⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.bundle_reg
    ready bit _ made _ bundleCall
  have pending := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.bundle_pending
    ready bit _ made single _ bundleCall
  have fits := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.bundle_fits raw bundled.2.1
  simp only at bundleReply
  subst bundleReply
  simp only [dite_eq_left fits] at supported
  obtain ⟨⟨acceptValue, acceptState⟩, acceptCall, supported⟩ := query_bind (supported := supported)
  obtain ⟨acceptReply, registered⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.accept_reg
    ready bit _ raw bundled fits _ acceptCall
  have pendingAccepted := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.accept_pending
    ready bit _ raw bundled owned pending fits _ acceptCall
  simp only at acceptReply
  subst acceptReply
  simp only at supported
  obtain ⟨⟨respValue, respState⟩, challengeCall, supported⟩ := query_bind (supported := supported)
  refine ⟨edPin, _, _, raw, fits, createState, bundleState, acceptState, (respValue, respState), createCall, made, single,
    bundleCall, bundled, pending, acceptCall, registered, pendingAccepted, challengeCall, ?_⟩
  rcases respValue with _ | response
  · exact Or.inl (congrArg Prod.snd (pure_run (supported := supported)))
  · simp only at supported
    by_cases serializedFits : response.serialized.length ≤ Usize.max
    · simp only [dite_eq_left serializedFits] at supported
      obtain ⟨finished, finishCall, supported⟩ := query_bind (supported := supported)
      refine Or.inr ⟨response, serializedFits, finished, rfl, finishCall, ?_⟩
      cases late with
      | none =>
        simp only at supported
        have same := pure_run (supported := supported)
        show result.2 = finished.2
        rw [same]
      | some request =>
        obtain ⟨⟨value, state⟩, readCall, supported⟩ := query_bind (supported := supported)
        have same := pure_run (supported := supported)
        exact ⟨value, by rw [same]; exact readCall⟩
    · simp only [dite_eq_right serializedFits] at supported
      exact Or.inl (congrArg Prod.snd (pure_run (supported := supported)))

/-- Right before the challenge the private transcript is exactly the three successful public registration entries, the lane-I public prefix with the Accept bytes as a slice; the selected challenge is still empty. -/
theorem accepted_transcript (ready : Ready (n := n)) (bit : Bool) (packet : Packet (n := n)) (returned : packet.val.1.ready = some ready)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (raw : Pqxdh.Bytes)
    (fits : raw.length ≤ Usize.max) (made bundled accepted : State ready)
    (createCall : ((some 0, made) : Option Nat × State ready) ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId))))).run (start packet ready returned)))
    (bundleCall : ((some raw, bundled) : Option Pqxdh.Bytes × State ready) ∈ support ((handler ready.initial.created
      ready.initial.credential bit (.inl (.inl (.inr (.bundle 0))))).run made))
    (acceptCall : ((some 0, accepted) : Option Nat × State ready) ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))))).run bundled)) :
    accepted.1.1.2.1.transcript = RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.entries
      edPin mlPin keyId (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits) 0 := by
  obtain ⟨createTrace, -⟩ := ordinary_trace ready bit _ _ _ createCall
  obtain ⟨bundleTrace, -⟩ := ordinary_trace ready bit _ _ _ bundleCall
  obtain ⟨acceptTrace, -⟩ := ordinary_trace ready bit _ _ _ acceptCall
  rw [acceptTrace, bundleTrace, createTrace]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.entries,
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.plaintext_bytes]
  rfl

/-- The fixture's source primitives, as the decoder and the original event read them. -/
noncomputable abbrev fixtureSrc : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup fixtureHmac).source

/-- A successful tagged Bundle publishes the KEM public key of the bundled owner as the PQ key of its Init packet's key tuple, and keeps every owner's immutable fields. -/
theorem bundle_key (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (owned : RegistrationNativeMldsa.Credential RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (index : Nat) (before after : Native) (previous next : Unit) (raw : Pqxdh.Bytes)
    (supported : ((.ok (some raw), after), next) ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
      fixtureTag fixtureHmac created owned (.inr (.bundle index))).run before).run previous)) :
    ∃ owner packet keys, before.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      keys.pqKey = owner.kemPublic ∧
      after.beacons.map RegistrationNativeOwnerFields.metadata = before.beacons.map RegistrationNativeOwnerFields.metadata := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle] at supported
  change ((.ok (some raw), after), next) ∈ support (((RegistrationNativePlatformExperiment.bundle coins
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup fixtureHmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation fixtureHmac) created
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source writer index).run before).run previous) at supported
  obtain ⟨-, packet, -, decoded, -, -⟩ := RegistrationNativePlatformNativeBundleFields.bundle coins
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup fixtureHmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation fixtureHmac) created reservePackets index
    before after previous next raw supported
  obtain ⟨owner, scalar, found, tuple⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityNativeTuple.bundle coins
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup fixtureHmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation fixtureHmac) created reservePackets index
    before after previous next raw supported
  have candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec RegistrationNativePlatformConcreteSource.wire) raw =
      some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, decoded, Option.bind_eq_bind, Option.bind_some]
    rfl
  rw [candidate, Option.bind_some] at tuple
  have kept := RegistrationNativePlatformBundleMetadata.native_bundle coins
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup fixtureHmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation fixtureHmac) created
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source writer index before after previous next _ supported
  exact ⟨owner, packet, _, found, decoded, tuple, rfl, kept⟩

/-- On the clock model, the positive client's Bundle bytes parse to an Init packet whose key tuple's PQ key is the KEM public key of the owner at slot 0 after Bundle. -/
theorem bundle_owner_key (ready : Ready (n := n)) (bit : Bool) (made : State ready) (createdFacts : Created made)
    (raw : Pqxdh.Bytes) (bundled : State ready)
    (bundleCall : ((some raw, bundled) : Option Pqxdh.Bytes × State ready) ∈ support ((handler ready.initial.created
      ready.initial.credential bit (.inl (.inl (.inr (.bundle 0))))).run made)) :
    ∃ packet keys, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys ∧
      ∀ owner, (nativeOf bundled).beacons[0]? = some owner → owner.kemPublic = keys.pqKey := by
  obtain ⟨actual, supported, same⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ made _ bundleCall
  obtain ⟨typed, reply, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.bundle_step
    ready.initial.created ready.initial.credential 0 made.1.1.1 actual supported
  obtain ⟨⟨fresh, present, phase⟩, -, -, -⟩ := createdFacts
  obtain ⟨⟨actualRaw, typedReply⟩, -⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle fixtureTag fixtureHmac
    ready.initial.created ready.initial.credential 0 fresh _ present phase _ _ native
  simp only at typedReply
  have value : actual.1 = some actualRaw := by
    rw [reply, typedReply]
    rfl
  have rawEq : raw = actualRaw := by
    have first := congrArg Prod.fst same
    simp only at first
    rw [value] at first
    exact Option.some.inj first
  subst rawEq
  have exact : ((.ok (some raw), actual.2.1.1.1.1), actual.2.1.1.1.2) ∈ support
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation fixtureTag fixtureHmac
        ready.initial.created ready.initial.credential (.inr (.bundle 0))).run (nativeOf made)).run made.1.1.1.1.1.1.2) := by
    rw [← typedReply]
    exact native
  obtain ⟨owner, packet, keys, found, decoded, tuple, key, kept⟩ := bundle_key ready.initial.created ready.initial.credential 0 _ _ _ _ raw exact
  have nativeEq : nativeOf bundled = actual.2.1.1.1.1 := congrArg (fun current => current.2.1.1.1.1.1.1.1) same
  refine ⟨packet, keys, decoded, tuple, fun later laterAt => ?_⟩
  have slot := congrArg (fun owners => owners[0]?) kept
  simp only [List.getElem?_map, found, ← nativeEq, laterAt, Option.map_some, Option.some.injEq] at slot
  rw [key]
  exact (congrArg (fun current => current.kemPublic) slot)

/-- Accept is a Server callback and keeps the native Beacon list. -/
theorem accept_beacons (ready : Ready (n := n)) (bit : Bool) (bundled accepted : State ready) (raw : Pqxdh.Bytes)
    (bundledFacts : Bundled bundled raw) (owned : ready.initial.credential = credential) (fits : raw.length ≤ Usize.max)
    (acceptCall : ((some 0, accepted) : Option Nat × State ready) ∈ support ((handler ready.initial.created ready.initial.credential bit
      (.inl (.inl (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))))).run bundled)) :
    (nativeOf accepted).beacons = (nativeOf bundled).beacons := by
  obtain ⟨⟨packet, -, -, read, -, -⟩, -⟩ := bundledFacts
  obtain ⟨actual, supported, same⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.ordinary_step
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit _ bundled _ acceptCall
  obtain ⟨typed, -, native⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.accept_step
    ready.initial.created ready.initial.credential raw fits packet read bundled.1.1.1 actual supported
  replace native := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.implementation_owned _ owned _ _ _ _ native
  have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept fixtureTag fixtureHmac
    ready.initial.created packet _ _ _ native
  have nativeEq : nativeOf accepted = actual.2.1.1.1.1 := congrArg (fun current => current.2.1.1.1.1.1.1.1) same
  rw [nativeEq]
  exact kept

/-- The tail (Finish and the late read) keeps the selected challenge of the private trace. -/
theorem tail_selected (ready : Ready (n := n)) (bit : Bool) (late : Option RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (reply : Option PqxdhServerRegistrationPublication.Response) (after final : State ready) (tail : Tail ready bit late reply after final) :
    final.1.1.2.1.selected = after.1.1.2.1.selected := by
  rcases tail with rfl | ⟨response, fits, finished, -, finishCall, rest⟩
  · rfl
  · obtain ⟨-, chosen, -⟩ := ordinary_trace
      ready bit _ after finished finishCall
    cases late with
    | none =>
      change final = finished.2 at rest
      rw [rest]
      exact chosen
    | some request =>
      obtain ⟨value, readCall⟩ := rest
      obtain ⟨-, base, -, -⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveSteps.read_step
        (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential bit request finished.2 _ readCall
      have kept := congrArg (fun current => current.2.1.selected) base
      exact kept.trans chosen

/-- The Bundle bytes decode, under the endpoint's canonical ledger codec, to the candidate of their Init packet. -/
theorem canonical_candidate (raw : Pqxdh.Bytes) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet) :
    PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec canonical) raw = some (RegistrationRootInput.candidate packet) := by
  have canonicalRead : RegistrationNativeWire.readInit canonical raw = some packet := decoded
  simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
    RegistrationNativeWire.ledgerCodec, canonicalRead, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- After Accept the source objects hold session 0's Server token: source token presence is the native session slot's presence. -/
theorem accepted_present (ready : Ready (n := n)) (accepted : State ready) (registered : Registered accepted) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects (controlConfiguration fixtureHmac)
      ready.initial.created ready.initial.credential accepted.1.1.1).tokens 0).isSome = true := by
  obtain ⟨⟨token, live, -, -⟩, -⟩ := registered
  have slot := congrFun (RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.source_presence
    (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential accepted.1.1.1.1) 0
  refine slot.trans ?_
  change ((nativeOf accepted).server.sessions[0]?).join.isSome = true
  rw [live]
  rfl

/-- The original pre-Build event J holds for a dispatch on session 0 of the accepted carrier with the three-entry registration transcript. -/
theorem accepted_J (ready : Ready (n := n)) (accepted : State ready) (registered : Registered accepted)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (transcript : accepted.1.1.2.1.transcript = RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.entries
      edPin mlPin keyId (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits) 0) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J fixtureSrc.crypto (RegistrationNativeWire.ledgerCodec canonical)
      (⟨0, RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application.length, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential accepted.1.1.1, accepted.1.1.2.1.transcript⟩ :
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Target Unit) := by
  obtain ⟨⟨token, live, -, -⟩, -⟩ := registered
  have present : ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects (controlConfiguration fixtureHmac)
      ready.initial.created ready.initial.credential accepted.1.1.1).tokens 0).isSome = true := by
    have slot := congrFun (RegistrationNativePlatformPublicAdapterInitialPayloadTokenAvailability.source_presence
      (controlConfiguration fixtureHmac) ready.initial.created ready.initial.credential accepted.1.1.1.1) 0
    refine slot.trans ?_
    change ((nativeOf accepted).server.sessions[0]?).join.isSome = true
    rw [live]
    rfl
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.J_public]
  have target : RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.publicTarget
      (⟨0, RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.application.length, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.sourceObjects (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential accepted.1.1.1, accepted.1.1.2.1.transcript⟩ :
        RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Target Unit) =
      RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.target edPin mlPin keyId
        (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits) 0 := by
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.publicTarget,
      RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.target, present, transcript]
  rw [target]
  have candidate := canonical_candidate raw packet decoded
  rw [← RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveNative.plaintext_bytes raw fits] at candidate
  exact RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.public_J
    (RegistrationNativeWire.ledgerCodec canonical) edPin mlPin keyId _ 0 _ (identity, keys) candidate
    (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.accepted_keys packet identity keys identityRead tupleRead)
    tupleRead

/-- A list whose first entry satisfies the predicate has first matching index 0. -/
theorem findIdx_zero {α : Type} (keys : List α) (key : α) (predicate : α → Bool) (first : keys[0]? = some key)
    (holds : predicate key = true) : keys.findIdx? predicate = some 0 := by
  cases keys with
  | nil => cases first
  | cons head rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at first
    subst first
    simp [List.findIdx?_cons, holds]

/-- On every supported run of the positive adversary on the clock model, the final private trace satisfies the original pre-Build event and the endpoint's deterministic decoder returns a witness on the final state. -/
theorem positive_found (bit : Bool) (packet : Packet (n := n)) (ready : Ready (n := n)) (returned : packet.val.1.ready = some ready)
    (result : Bool × State ready)
    (supported : result ∈ support (modelRun RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveFixture.positiveAdversary
      bit packet ready returned)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible fixtureSrc.crypto
      (RegistrationNativeWire.ledgerCodec canonical) result.2.1.1.2.1 = true ∧
    ∃ w, RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode fixtureSrc canonical controlBudget result.2.1.1.2.1 result.2.2
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
        ready.initial.created ready.initial.credential result.2.1.1.1).backend.2.2 = some w := by
  obtain ⟨owned, edPin, mlPin, keyId, raw, fits, made, bundled, accepted, challenged, createCall, madeFacts, -, bundleCall,
    bundledFacts, -, acceptCall, registered, pending, challengeCall, tail⟩ :=
    schedule _ bit packet ready returned result supported
  have transcript := accepted_transcript
    ready bit packet returned edPin mlPin keyId raw fits made bundled accepted createCall bundleCall acceptCall
  have registeredCopy := registered
  obtain ⟨⟨token, live, pinned, binding⟩, counter, matching, ⟨selected, found, vacant⟩, chosen, -, -⟩ := registeredCopy
  obtain ⟨-, selectedSet, frozenSet, -, -, -⟩ :=
    RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRunPrefix.challenge_reg ready bit accepted owned token
      live pinned binding counter matching selected found vacant chosen challenged challengeCall
  have finalSelected := (tail_selected ready bit _ _ _ _ tail).trans selectedSet
  obtain ⟨-, finalFrozen, -⟩ := RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveRun.tail_later
    ready bit _ _ _ _ tail
  have bundledCopy := bundledFacts
  obtain ⟨⟨packetRead, identity, keysRead, decodedRead, identityRead, tupleRead⟩, -⟩ := bundledFacts
  have original := accepted_J ready accepted registered edPin mlPin keyId raw fits packetRead identity keysRead decodedRead
    identityRead tupleRead transcript
  refine ⟨?_, ?_⟩
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.eligible, finalSelected, Option.any_some,
      decide_eq_true_eq]
    exact original
  · obtain ⟨clock, frozen, payload, timed, frozenAt, session, -, -, opened⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_opening (called := supported) (selected := finalSelected)
    have frozenEq : frozen = accepted.1.1.1 := Option.some.inj (frozenAt.symm.trans (finalFrozen.trans frozenSet))
    subst frozenEq
    obtain ⟨-, owner, initial, oneTime, ownerAt, -⟩ := pending
    obtain ⟨-, -, pair, -, -, -, -, row, pairKey, -⟩ :=
      RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialized_opening_owner_row (called := supported)
        (selected := finalSelected) (stored := frozenAt) (index := 0) (owner := owner) (found := ownerAt)
    obtain ⟨packetKey, keys, decodedKey, tupleKey, ownerKey⟩ := bundle_owner_key ready bit made madeFacts raw bundled bundleCall
    have beacons := accept_beacons ready bit bundled accepted raw bundledCopy owned fits acceptCall
    have keyEq : owner.kemPublic = keys.pqKey := ownerKey owner (by rw [← beacons]; exact ownerAt)
    have samePacket : packetKey = packetRead := Option.some.inj (decodedKey.symm.trans decodedRead)
    subst samePacket
    have sameKeys : keys = keysRead := Option.some.inj (tupleKey.symm.trans tupleRead)
    subst sameKeys
    obtain ⟨tok, tokenAt⟩ := Option.isSome_iff_exists.mp (accepted_present ready accepted registered)
    have openedBase : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.openingAt clock.sourceOrdinal
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.basePhysical (controlConfiguration fixtureHmac)
          ready.initial.created ready.initial.credential result.2.1.1.1).backend.2.2 = some
        ⟨.inl (.inr (.build clock.session (some payload))), RegistrationNativePlatformPublicAdapterSourceEvents.store
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (controlConfiguration fixtureHmac)
            ready.initial.created ready.initial.credential accepted.1.1.1)⟩ := opened
    have clockZero : clock.session = 0 := session
    have parsed : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal canonical
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix accepted.1.1.2.1.transcript) 0 = some 0 := by
      rw [transcript]
      simp [RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal,
        RegistrationNativePlatformPublicAdapterTargetCoordinates.ordinalFrom,
        RegistrationNativePlatformPublicAdapterTargetCoordinates.returns,
        RegistrationNativePlatformPublicAdapterTargetCoordinates.parses,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry,
        RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.entries]
    have encapsulation : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey fixtureSrc.crypto
        (RegistrationNativeWire.ledgerCodec canonical)
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix accepted.1.1.2.1.transcript) 0 =
          some keys.pqKey := by
      have accepted := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPacket.accepted_keys
        packetKey identity keys identityRead tupleRead
      have acceptedFixture : PqxdhDeploymentTranscript.acceptedKeys fixtureSrc.crypto (RegistrationRootInput.candidate packetKey) =
          some (identity, keys) := accepted
      rw [transcript]
      simp [RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix,
        RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationEntry,
        RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.entries,
        PqxdhDeploymentTranscript.acceptOf,
        canonical_candidate raw packetKey decodedRead, acceptedFixture]
    have creation : ((RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (controlConfiguration fixtureHmac)
          ready.initial.created ready.initial.credential accepted.1.1.1)).backend.1.pool.keys.map Prod.fst).findIdx?
          (fun key => decide (key = keys.pqKey)) = some 0 :=
      findIdx_zero _ pair.1 _ (by rw [List.getElem?_map, row]; rfl) (by simp [pairKey, keyEq])
    have count : 0 < (RegistrationNativePlatformPublicAdapterSourceEvents.store
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (controlConfiguration fixtureHmac)
          ready.initial.created ready.initial.credential accepted.1.1.1)).nextOwner := by
      have owners : (RegistrationNativePlatformPublicAdapterSourceEvents.store
          (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (controlConfiguration fixtureHmac)
            ready.initial.created ready.initial.credential accepted.1.1.1)).nextOwner = (nativeOf accepted).beacons.length :=
        accepted.1.1.1.1.2.base.ownerCount
      rw [owners]
      exact (List.getElem?_eq_some_iff.mp ownerAt).1
    apply Option.isSome_iff_exists.mp
    simp only [RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode, finalSelected, timed, openedBase,
      Option.bind_eq_bind, Option.bind_some, clockZero, tokenAt, parsed, encapsulation, creation, count]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode

-- dependency guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.ordinary_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.ordinary_trace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.schedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accepted_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accepted_transcript

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.fixtureSrc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.fixtureSrc

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.bundle_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.bundle_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.bundle_owner_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.bundle_owner_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accept_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accept_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.tail_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.tail_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.canonical_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.canonical_candidate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accepted_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accepted_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accepted_J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.accepted_J

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.findIdx_zero' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.findIdx_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.positive_found' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadPositiveDecode.positive_found
