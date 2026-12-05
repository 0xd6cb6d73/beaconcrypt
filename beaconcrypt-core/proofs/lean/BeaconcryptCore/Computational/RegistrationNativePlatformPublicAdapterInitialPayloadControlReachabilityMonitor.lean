-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor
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



open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Admissible)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix (target entries)
open PqxdhDeploymentTranscript
open PqxdhEd25519EufCma
variable {S Reader Response : Type}

def opening (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) : Monitor :=
  recordOrdinary (.inr (.accept raw)) (some session)
    (recordOrdinary (.inr (.bundle 0)) (some (TranscriptAuthParts.absSlice raw))
      (recordOrdinary (.inr (.create edPin.to_slice mlPin.to_slice keyId)) (some 0) {}))

/-- The literal admitted challenge freezes the same available public session and three public receipts before every possible Build reply. -/
theorem snapshot (bit : Bool) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) (left right : Slice U8) (admitted : Admissible left right)
    (result : Option PqxdhServerRegistrationPublication.Response × Monitor)
    (supported : result ∈ support ((challenge bit session left right).run (opening edPin mlPin keyId raw session))) :
    result.2.selected = some (target edPin mlPin keyId raw session) := by
  have gate : !(opening edPin mlPin keyId raw session).selected.isSome ∧ Admissible left right := ⟨rfl, admitted⟩
  simp only [challenge, StateT.run, ite_eq_left gate, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨reply, _called, returned⟩ := supported
  have selected := congrArg (fun value => value.2.selected) returned
  simpa [opening, recordOrdinary, availability, target, entries] using selected

/-- Any actual Native interpretation retains that same frozen public target, including refused or failed source Build replies. -/
theorem interpreted_snapshot (implementation : QueryImpl Native (StateT S ProbComp)) (before : S)
    (bit : Bool) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) (left right : Slice U8) (admitted : Admissible left right)
    (result : (Option PqxdhServerRegistrationPublication.Response × Monitor) × S)
    (supported : result ∈ support ((simulateQ implementation
      ((challenge bit session left right).run (opening edPin mlPin keyId raw session))).run before)) :
    result.1.2.selected = some (target edPin mlPin keyId raw session) := by
  apply snapshot bit edPin mlPin keyId raw session left right admitted result.1
  apply OracleComp.support_simulateQ_run'_subset implementation _ before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

/-- Once the actual public prefix qualifies, the unchanged final eligibility event remains true for every Build outcome. -/
theorem eligible (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (bit : Bool) (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (raw : Slice U8) (session : Nat) (left right : Slice U8) (admitted : Admissible left right)
    (candidate : Phase1Candidate) (keys : Ed25519PublicKey × Phase1KeyTuple)
    (decoded : candidateOf codec (TranscriptAuthParts.absSlice raw) = some candidate)
    (accepted : acceptedKeys crypto candidate = some keys)
    (tuple : PqxdhDeploymentPublishedTuple.candidateTuple candidate = some keys.2)
    (result : Option PqxdhServerRegistrationPublication.Response × Monitor)
    (supported : result ∈ support ((challenge bit session left right).run (opening edPin mlPin keyId raw session))) :
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible crypto codec result.2.selected = true := by
  rw [snapshot bit edPin mlPin keyId raw session left right admitted result supported,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityCheck.eligible_eq]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPublicPrefix.check
    codec edPin mlPin keyId raw session candidate keys decoded accepted tuple

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.snapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.interpreted_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.interpreted_snapshot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityMonitor.eligible
