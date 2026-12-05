-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityWriter
import BeaconcryptCore.Computational.RegistrationNativeIdentityEdProgress
import BeaconcryptCore.Computational.RegistrationRawSealBridge
/-! The exact initialized concrete control reaches the same ordinary source frontend under its unchanged public eligibility observer. This operational rewrite does not yet prove that the event has positive probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases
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
open RegistrationSigning (replyTailMatches signingMessageValues)

def attachment {size : Usize} (message : Std.Array U8 size) (width : Usize)
    (length : 64 + size.val = width.val) : Std.Array U8 width :=
  ⟨List.replicate 64 0#u8 ++ message.val, by
    rw [List.length_append, List.length_replicate, message.property, length]⟩

/-- The literal attached control signature is the exact source byte packer output. -/
theorem packed {size : Usize} (message : Std.Array U8 size) (width : Usize)
    (length : 64 + size.val = width.val) :
    RegistrationAuthenticationShared.openedBytes (some (List.replicate 64 0 ++ absBytes message)) =
      .Some (attachment message width length).to_slice := by
  have bytes : TranscriptAuthParts.absSlice (attachment message width length).to_slice =
      List.replicate 64 0 ++ absBytes message := by
    simp [TranscriptAuthParts.absSlice, attachment, Std.Array.to_slice, absBytes, absByte]
  rw [← bytes]
  exact RegistrationRawSealBridge.opened_roundtrip _

private theorem attachment_tail {size : Usize} (message : Std.Array U8 size) (width : Usize)
    (length : 64 + size.val = width.val) :
    64 ≤ (attachment message width length).to_slice.val.length ∧
      (attachment message width length).to_slice.val.drop 64 = message.val := by
  constructor
  · change 64 ≤ (List.replicate 64 0#u8 ++ message.val).length
    simp only [List.length_append, List.length_replicate]
    omega
  · change (List.replicate 64 0#u8 ++ message.val).drop 64 = _
    simp

/-- The actual fixed-width prekey signature advances the extracted source to its one-time stage. -/
theorem prekey (pending : registration.BeaconEd25519Signing) (stage : pending.stage = .PreKey) :
    ∃ next, pending.resume (RegistrationAuthenticationShared.openedBytes
      (some (List.replicate 64 0 ++ absBytes pending.state.started.message.prekey))) =
        .ok (.Ed25519SigningRequested next) ∧ next.stage = .OneTimeKey ∧
      {next.state with pre_key := pending.state.pre_key} = pending.state := by
  rw [packed _ 98#usize rfl]
  have tail := attachment_tail pending.state.started.message.prekey 98#usize rfl
  obtain ⟨next, resumed, nextStage, _copied, retained⟩ := RegistrationNativeIdentityEdProgress.prekey pending
    (attachment pending.state.started.message.prekey 98#usize rfl).to_slice stage
    (by simpa only [replyTailMatches, signingMessageValues, stage] using tail)
    (attachment pending.state.started.message.prekey 98#usize rfl).property
  exact ⟨next, resumed, nextStage, retained⟩

/-- The actual one-time attachment advances source control without replacing any other input. -/
theorem one_time (pending : registration.BeaconEd25519Signing) (stage : pending.stage = .OneTimeKey) :
    ∃ next, pending.resume (RegistrationAuthenticationShared.openedBytes
      (some (List.replicate 64 0 ++ absBytes pending.state.started.message.one_time_key))) =
        .ok (.Ed25519SigningRequested next) ∧ next.stage = .PqKey ∧
      {next.state with one_time_key := pending.state.one_time_key} = pending.state := by
  rw [packed _ 98#usize rfl]
  have tail := attachment_tail pending.state.started.message.one_time_key 98#usize rfl
  obtain ⟨next, resumed, nextStage, _copied, retained⟩ := RegistrationNativeIdentityEdProgress.one_time pending
    (attachment pending.state.started.message.one_time_key 98#usize rfl).to_slice stage
    (by simpa only [replyTailMatches, signingMessageValues, stage] using tail)
    (attachment pending.state.started.message.one_time_key 98#usize rfl).property
  exact ⟨next, resumed, nextStage, retained⟩

/-- The full PQ attachment reaches the actual request-hash continuation at its required source width. -/
theorem pq_key (pending : registration.BeaconEd25519Signing) (stage : pending.stage = .PqKey) :
    ∃ next, pending.resume (RegistrationAuthenticationShared.openedBytes
      (some (List.replicate 64 0 ++ absBytes pending.state.started.message.pq_key))) =
        .ok (.HashRequested next) ∧
      {next.state with pq_key := pending.state.pq_key} = pending.state := by
  rw [packed _ 1249#usize rfl]
  have tail := attachment_tail pending.state.started.message.pq_key 1249#usize rfl
  obtain ⟨next, resumed, _copied, retained⟩ := RegistrationNativeIdentityEdProgress.pq_key pending
    (attachment pending.state.started.message.pq_key 1249#usize rfl).to_slice stage
    (by simpa only [replyTailMatches, signingMessageValues, stage] using tail)
    (attachment pending.state.started.message.pq_key 1249#usize rfl).property
  exact ⟨next, resumed, retained⟩

/-- The actual control ML primitive succeeds only through the existing ownership check on this same generated credential. -/
theorem owned (request : registration.MldsaSigningRequest) (matching : request.public_key = credential.publicKey) :
    RegistrationNativeMldsa.owned source credential request = pure (.Some signature.to_slice) := by
  rw [RegistrationNativeMldsa.owned_match source credential request matching,
    RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.signed]


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.packed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.prekey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.one_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.one_time

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.pq_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.pq_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.owned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityPhases.owned
