-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryTargetFields
import BeaconcryptCore.Computational.RegistrationNativeIdentityOriginLedger
import BeaconcryptCore.Computational.RegistrationNativeLorCanonical
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeBundleFields
import BeaconcryptCore.Computational.RegistrationNativeLedgerJournal
import BeaconcryptCore.Computational.RegistrationNativePrekeyPublicationTrace
import BeaconcryptCore.Computational.RegistrationNativeIdentityPublicationTrace
/-! The exceptional original public initial-target event gives the existing changed-prekey origin event on the same complete actual dynamic-writer source run. Its historical Accept and bundle are derived from the real frozen prefix, so no successful Build, publication of a response, Finish or peer-designation condition is required. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeChanged
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

variable {A : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "typed" => RegistrationNativePlatformOrdinaryKemClientJournal.actual setup checks wire route representation created credential
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "native" => RegistrationNativeRawAdapter.handler canonical typed
open RegistrationNativeOwnerRoster (Prefix)
open RegistrationNativePrekeyPublicationTrace (publication)
open RegistrationNativeOwnerFields (metadata)

open PqxdhEd25519EufCma (Phase1Candidate Phase1KeyTuple Ed25519PublicKey)
open PqxdhDeploymentInterface (FreshBounds Mode Budget Handle)
open RegistrationNativePrekeyEvents (Pinned GoodApp)
variable (shortRejects : ∀ (publicKey : Ed25519PublicKey) bytes, bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
include shortRejects


open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget designationPrefix)

/-- An original changed-prekey initial target is charged to the same original source origin event, independently of later payload-dependent failures. -/
theorem changed (bounds : FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : Native × Platform)
    (result : (A × Monitor) × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical
      created.server.server.metadata.sender bounds typed .P (compile bit work {}) before))
    (target : PublicTarget) (stored : result.1.2.selected = some target)
    (exception : RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) target) :
    RegistrationNativeIdentityOriginEvents.Changed setup.joint canonical result.2.1.transcript result.2.2.1.beacons := by
  obtain ⟨_present, candidate, keys, index, received, verified, _created, published, different⟩ := exception
  obtain ⟨raw, acceptedPrefix, candidateFound⟩ := Option.bind_eq_some_iff.mp received
  have acceptedFull := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.accepted
    setup.source.crypto canonical created.server.server.metadata.sender bounds typed bit work before result supported target stored raw acceptedPrefix
  have publishedFull := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published
    setup.source.crypto canonical created.server.server.metadata.sender bounds typed bit work before result supported target stored candidate keys.2.pqKey index published
  obtain ⟨_packet, bundledPacket, _identity, _pq⟩ := published
  obtain ⟨publishedRaw, bundledPrefix, _read⟩ := Option.bind_eq_some_iff.mp bundledPacket
  have bundledFull := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled
    setup.source.crypto canonical created.server.server.metadata.sender bounds typed bit work before result supported target stored index publishedRaw bundledPrefix
  obtain ⟨owner, found, prekey⟩ := RegistrationNativePlatformOrdinaryTargetFields.published_at
    setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      bounds .P (compile bit work {}) before result supported index publishedRaw bundledFull
  have samePublished := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published_prekey
    setup.source.crypto canonical created.server.server.metadata.sender bounds typed bit work before result supported target stored index publishedRaw bundledPrefix
  have changedOwner : keys.2.prekey ≠ PqxdhPhase2InputBytes.word owner.prekeyPublic := by
    intro equal
    apply different
    simp only [RegistrationNativePrekeyEvents.acceptedAt, acceptedPrefix, Option.bind_some, candidateFound, verified, Option.map_some]
    rw [samePublished, prekey, equal]
  have encoding := RegistrationNativePlatformOrdinaryTargetFields.publishes_identity
    setup checks route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      bounds .P (compile bit work {}) before result supported candidate keys.2.pqKey index owner found publishedFull
  have matched := RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionPublicTuple.identity
    setup shortRejects candidate keys owner verified encoding
  have consistent := RegistrationNativeFullCompiler.ledger_projection setup.source.crypto canonical
    created.server.server.metadata.sender bounds typed .P (compile bit work {}) before result supported
  exact RegistrationNativeIdentityOriginLedger.same_session_changed setup canonical shortRejects
    (result.1, (result.2.1, result.2.2.1)) consistent target.session raw candidate keys.1 keys.2 owner
      (List.mem_of_getElem? found) acceptedFull candidateFound verified matched changedOwner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeChanged.changed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeChanged.changed
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginNativeChanged
