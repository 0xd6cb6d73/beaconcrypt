-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The actual honest Create, Bundle, Accept and Build prefix supplies four exact public ledger receipts at owner zero and session zero. Its actual decoded Bundle supplies the authenticated candidate and published PQ key. The cold owner, replay and session fields are local source cuts that the final witness derives from its own actual startup packet. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (rawRun)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore nativeCommand)

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw (typedRun)
open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix (PrefixTrace prefix_trace)
open RegistrationNativePlatformPublicAdapterLiveDisclosureServerOwnership (image)
private abbrev Response := PqxdhServerRegistrationPublication.Response
private abbrev PrefixResult (n : Nat) := ((Option Response × Ledger) × Native n) × Unit
private theorem result_some {X : Type} (value : RustM (Option X)) (answer : X)
    (returned : RegistrationNativeRawAdapter.resultOption value = some answer) : value = .ok (some answer) := by
  cases value with
  | ok value => cases value <;> simp_all [RegistrationNativeRawAdapter.resultOption]
  | fail _ => cases returned
  | div => cases returned

private theorem create_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (serverKid : U64) (before : Native n) (previous : Unit)
    (result : (Option Nat × Native n) × Unit) (index : Nat)
    (empty : before.beacons = []) (returned : result.1.1 = some index)
    (supported : result ∈ support (rawRun sharedTag hmac created owned
      (nativeCore (.inr (.create edPin.to_slice mlPin.to_slice serverKid))) before previous)) :
    index = 0 ∧ image result.1.2 = image before ∧
      ∃ owner, result.1.2.beacons[0]? = some owner ∧ owner.phase = .fresh := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.create, support_map] at supported
  obtain ⟨typed, called, same⟩ := supported
  cases same
  obtain ⟨owner, reply, present, fresh, _binding, _pin, frame⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created owned
      edPin mlPin serverKid before previous typed called
  simp only [empty, List.length_nil] at reply present
  change RegistrationNativeRawAdapter.resultOption typed.1.1 = some index at returned
  rw [reply] at returned
  have index : index = 0 := Option.some.inj returned.symm
  exact ⟨index, frame, owner, present, fresh⟩

private theorem bundle_fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (before : Native n) (previous : Unit)
    (owner : RegistrationNativeBeaconFrontend.Owner control) (present : before.beacons[0]? = some owner)
    (fresh : owner.phase = .fresh) (result : (Option Pqxdh.Bytes × Native n) × Unit) (raw : Pqxdh.Bytes)
    (returned : result.1.1 = some raw)
    (supported : result ∈ support (rawRun sharedTag hmac created owned (nativeCore (.inr (.bundle 0))) before previous)) :
    image result.1.2 = image before ∧
    ∃ packet identity keys, RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet ∧
      PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity ∧
      PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.bundle, support_map] at supported
  obtain ⟨typed, called, same⟩ := supported
  cases same
  change RegistrationNativeRawAdapter.resultOption typed.1.1 = some raw at returned
  have reply := result_some typed.1.1 raw returned
  obtain ⟨_success, frame⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle
    sharedTag hmac created owned 0 owner before present fresh previous typed called
  have publishedCall : ((.ok (some raw), typed.1.2), typed.2) ∈ support
      (((implementation sharedTag hmac created owned (.inr (.bundle 0))).run before).run previous) := by
    rw [← reply]
    exact called
  obtain ⟨packet, identity, keys, decoded, identityRead, tupleRead, _length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published sharedTag hmac created owned
      0 before typed.1.2 previous typed.2 raw publishedCall
  exact ⟨frame, packet, identity, keys, decoded, identityRead, tupleRead⟩

private theorem accept_zero (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max)
    (packet : registration.InitPacket) (identity : PqxdhEd25519EufCma.Ed25519PublicKey)
    (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : Native n) (previous : Unit) (result : (Option Nat × Native n) × Unit) (index : Nat)
    (empty : before.server.consumed = []) (sessions : before.server.sessions = []) (returned : result.1.1 = some index)
    (supported : result ∈ support (rawRun sharedTag hmac created owned
      (nativeCore (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) before previous)) : index = 0 := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlRaw.accept sharedTag hmac created owned raw fits packet decoded,
    support_map] at supported
  obtain ⟨typed, called, same⟩ := supported
  cases same
  change RegistrationNativeRawAdapter.resultOption typed.1.1 = some index at returned
  have reply := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccept.configured sharedTag hmac created owned
    packet identity keys identityRead tupleRead before empty previous typed called
  simp only [sessions, List.length_nil] at reply
  rw [reply] at returned
  exact Option.some.inj returned.symm

private theorem plaintext_bytes (bytes : Pqxdh.Bytes) (fits : bytes.length ≤ Usize.max) :
    TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext bytes fits) = bytes := by
  simp [RegistrationNativePlatformOrdinarySourceRouting.plaintext, TranscriptAuthParts.absSlice, List.map_map, Function.comp_def]

/-- The four public registration receipts at their actual zero owner and zero session handles. -/
def entries (edPin : Std.Array U8 32#usize) (serverKid : U64) (raw : Pqxdh.Bytes) (response : Response) :
    List PqxdhDeploymentInterface.Entry :=
  [⟨.inl (.inr (.create (TranscriptAuthParts.absSlice edPin.to_slice) serverKid)), some 0⟩,
   ⟨.inl (.inr (.bundle 0)), some raw⟩,
   ⟨.inl (.inr (.accept raw)), some 0⟩,
   ⟨.inl (.inr (.build 0 none)), some response⟩]

/-- Actual supported honest callbacks derive their complete four-entry public transcript and the same authenticated published candidate, given only the local cold owner/replay/session fields. -/
theorem fields (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (serverKid : U64)
    (before : Native n) (previous : Unit) (response : Response) (result : PrefixResult n)
    (owners : before.beacons = []) (consumed : before.server.consumed = []) (sessions : before.server.sessions = [])
    (returned : result.1.1.1 = some response)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
      sharedTag hmac created owned bounds RegistrationNativeLedger.empty
      (RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.prefixClient edPin mlPin serverKid) before previous)) :
    ∃ raw candidate identity keys, result.1.1.2.ledger.transcript = entries edPin serverKid raw response ∧
      PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire) raw = some candidate ∧
      PqxdhDeploymentTranscript.acceptedKeys (taggedSetup sharedTag hmac).source.crypto candidate = some (identity, keys) ∧
      PqxdhDeploymentTranscript.publishedPq candidate = some keys.pqKey := by
  obtain ⟨ownerIndex, raw, fits, sessionIndex, createdReply, bundled, accepted, built, createCall, createReply,
    bundleCall, bundleReply, acceptCall, acceptReply, _buildCall, _buildReply, sameResult⟩ :=
    prefix_trace sharedTag hmac created owned bounds edPin mlPin serverKid before previous response result returned supported
  obtain ⟨ownerIndexEq, createFrame, owner, present, fresh⟩ :=
    create_fields sharedTag hmac created owned edPin mlPin serverKid before previous createdReply ownerIndex owners createReply createCall
  subst ownerIndex
  obtain ⟨bundleFrame, packet, identity, keys, decoded, identityRead, tupleRead⟩ :=
    bundle_fields sharedTag hmac created owned createdReply.1.2 createdReply.2 owner present fresh bundled raw bundleReply bundleCall
  have totalFrame := bundleFrame.trans createFrame
  have consumedNow := congrArg (fun value => value.2.2.1) totalFrame
  have sessionsNow := congrArg (fun value => value.2.2.2) totalFrame
  change bundled.1.2.server.consumed = before.server.consumed at consumedNow
  change bundled.1.2.server.sessions = before.server.sessions at sessionsNow
  have sessionIndexEq := accept_zero sharedTag hmac created owned raw fits packet identity keys decoded identityRead tupleRead
    bundled.1.2 bundled.2 accepted sessionIndex (consumedNow.trans consumed) (sessionsNow.trans sessions) acceptReply acceptCall
  subst sessionIndex
  have read : RegistrationNativeWire.readInit wire raw = some packet := decoded
  have candidate : PqxdhDeploymentTranscript.candidateOf (RegistrationNativeWire.ledgerCodec wire) raw =
      some (RegistrationRootInput.candidate packet) := by
    simp only [PqxdhDeploymentTranscript.candidateOf, PqxdhRegistrationJointRawSignatures.candidate,
      RegistrationNativeWire.ledgerCodec, read, Option.bind_eq_bind, Option.bind_some]
    rfl
  refine ⟨raw, RegistrationRootInput.candidate packet, identity, keys, ?_, candidate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlReachabilityPacket.accepted_keys hmac packet identity keys identityRead tupleRead,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.published_pq _ keys tupleRead⟩
  rw [sameResult]
  change [⟨.inl (.inr (.create (TranscriptAuthParts.absSlice edPin.to_slice) serverKid)), some 0⟩,
    ⟨.inl (.inr (.bundle 0)), some raw⟩,
    ⟨.inl (.inr (.accept (TranscriptAuthParts.absSlice (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))), some 0⟩,
    ⟨.inl (.inr (.build 0 none)), some response⟩] = entries edPin serverKid raw response
  rw [plaintext_bytes]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix.entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix.entries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix.fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlSourcePrefix.fields
