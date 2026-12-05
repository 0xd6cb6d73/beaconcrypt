-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix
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
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ designationPrefix designationEntry)
open PqxdhDeploymentTranscript
variable {Reader Response : Type}

def entries (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) : List RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Entry :=
  [⟨.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)), some 0⟩,
    ⟨.inl (.inr (.bundle 0)), some (TranscriptAuthParts.absSlice raw)⟩,
    ⟨.inl (.inr (.accept raw)), some session⟩]

def target (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) : PublicTarget := ⟨session, true, entries edPin mlPin keyId raw session⟩

/-- The existing unsigned tuple parser supplies precisely the PQ publication component used by broad designation. -/
theorem published_pq (candidate : Phase1Candidate) (keys : Phase1KeyTuple)
    (parsed : PqxdhDeploymentPublishedTuple.candidateTuple candidate = some keys) :
    publishedPq candidate = some keys.pqKey := by
  simp only [PqxdhDeploymentPublishedTuple.candidateTuple, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at parsed
  obtain ⟨_pre, _splitPre, _one, _splitOne, pq, splitPq, _prekey, _preParsed, _oneTime, _oneParsed, pqKey, pqParsed, same⟩ := parsed
  have key : pqKey = keys.pqKey := congrArg Phase1KeyTuple.pqKey same
  simp only [publishedPq, splitPq, Option.bind_some, pqParsed, key]

/-- The original public frozen event holds for the actual three successful public receipts; eligibility uses no final Build or Finish success. -/
theorem public_J (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (raw : Slice U8) (session : Nat)
    (candidate : Phase1Candidate) (keys : Ed25519PublicKey × Phase1KeyTuple)
    (decoded : candidateOf codec (TranscriptAuthParts.absSlice raw) = some candidate)
    (accepted : acceptedKeys crypto candidate = some keys)
    (tuple : PqxdhDeploymentPublishedTuple.candidateTuple candidate = some keys.2) :
    PublicJ crypto codec (target edPin mlPin keyId raw session) := by
  have pinPresent : (PqxdhDeploymentInterface.parsePin (absBytes edPin)).isSome = true := by
    rw [PqxdhDeploymentInterface.parsePin_isSome]
    simp
  obtain ⟨pin, pinned⟩ := Option.isSome_iff_exists.mp pinPresent
  refine ⟨rfl, candidate, keys, 0, ?_, accepted, ?_, candidate, ?_, rfl, published_pq candidate keys.2 tuple⟩
  · simpa [target, entries, designationPrefix, designationEntry, acceptOf] using decoded
  · simp [target, entries, designationPrefix, designationEntry, summarize, step, stepCommand, Summary.empty,
      show TranscriptAuthParts.absSlice edPin.to_slice = absBytes edPin from rfl, pinned]
  · simpa [target, entries, designationPrefix, designationEntry, bundleOf] using decoded

/-- The finite unchanged eligibility checker reaches true on that same public prefix and actual token-presence bit. -/
theorem check (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (raw : Slice U8) (session : Nat)
    (candidate : Phase1Candidate) (keys : Ed25519PublicKey × Phase1KeyTuple)
    (decoded : candidateOf codec (TranscriptAuthParts.absSlice raw) = some candidate)
    (accepted : acceptedKeys crypto candidate = some keys)
    (tuple : PqxdhDeploymentPublishedTuple.candidateTuple candidate = some keys.2) :
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.check crypto codec
      (target edPin mlPin keyId raw session) = true :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.check_iff crypto codec _).2
    (public_J codec edPin mlPin keyId raw session candidate keys decoded accepted tuple)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.published_pq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.published_pq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.public_J' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.public_J

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.check
