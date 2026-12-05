-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening
import BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds
/-! Exact query bills for the shared ordinary/registration payload-opening adapter. Local metadata framing and malformed rejection add no oracle call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening
open RawCtxSelectedMessageKey CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownBounds

/-- The local validation either rejects or makes one actual component call before the optional plaintext reply. -/
theorem call_bound (slot : Nat) (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    (call slot input).IsTotalQueryBound 1 := by
  unfold call
  split
  · simp [IsTotalQueryBound]
  · split
    · cases input.material <;> simp [IsTotalQueryBound]
    · simp [IsTotalQueryBound]

/-- Only unavailable selected material spends a selected raw slot, including failed commitment or AEAD verification. -/
theorem call_raw_bound (slot : Nat) (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    (call slot input).IsQueryBoundP (TargetClass IsRawQuery)
      (match input.material with | .hidden _ => 1 | .known _ => 0) := by
  unfold call
  split
  · simp
  · split
    · cases input.material <;> simp [TargetClass, IsRawQuery]
    · simp

/-- Known material keeps its shared commitment-hash allowance; selected raw hashing is charged inside the ordinary challenger. -/
theorem call_hash_bound (slot : Nat) (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    (call slot input).IsQueryBoundP HashRoute
      (match input.material with | .hidden _ => 0 | .known _ => 1) := by
  unfold call
  split
  · simp
  · split
    · cases input.material <;> simp [HashRoute, AdaptiveCtxQueryBounds.SourceHash,
        AdaptiveCtxSharedReplayBounds.ModeHash, AdaptiveCtxQueryBounds.SourceWork]
    · simp

/-- Neither successful nor rejected payload opening requests a selected seal or explicit random coin. -/
theorem call_other_bounds (slot : Nat) (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) :
    (call slot input).IsQueryBoundP (TargetClass AdaptiveCtxQueryBounds.SourceSeal) 0 ∧
      (call slot input).IsQueryBoundP UniformRoute 0 := by
  unfold call
  split
  · simp
  · split
    · cases input.material <;> simp [TargetClass, AdaptiveCtxQueryBounds.SourceSeal,
        UniformRoute, AdaptiveCtxQueryBounds.SourceUniform]
    · simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_hash_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_hash_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_other_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_other_bounds

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_hash_bound includes [BeaconcryptCore.Computational.RawCtxFrameDecoding.fromPayload]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.encode, BeaconcryptCore.Computational.RawCtxFrameDecoding.fromPayload]
