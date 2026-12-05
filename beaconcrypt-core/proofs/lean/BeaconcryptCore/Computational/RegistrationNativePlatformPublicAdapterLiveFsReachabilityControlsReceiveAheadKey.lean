-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore
/-! Key identity for the receive-ahead negative control. The receive-ahead modules describe the material a receiver stores for a skipped sequence as the decoded output of the control's fixed functional KDF interpreter applied to a chain (`interpretedStep (execute hmac) chain`). The live forward-secrecy witness describes the tested message key through private lineage handles (`chainOf`, `materialOf`, `RawCtxLiveLineage.forbidden`). Both are the same total decode of the same HKDF response of the same chain bytes and ratchet label, so on every handle the interpreted material is the handle's material, the interpreted next chain is the handle's next chain, the key bytes are the bytes of the handle's first-key chain, and iterating the interpreted step walks the source lineage positions. Consequently the material the receiver stores for the tested send is a blocked value of the witness. These hold for every shared KEM tag and every HMAC of the control and add no premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel (step keyAt)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadOwner (execute)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget (sendInput)
open RawCtxSourceChainHandles (Chain chainOf materialOf)
open RawCtxSourceLineagePositions (inputAt)
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

/-- The interpreted material at a handle's chain is that handle's source material. -/
theorem material_handle (sharedTag : RootOutput) (hmac : HmacSha512) {Atom : Type} (roots : Atom → RatchetChain)
    (input : Chain Atom) :
    (interpretedStep (execute hmac) (chainOf (taggedSetup sharedTag hmac).source roots input)).material =
      materialOf (taggedSetup sharedTag hmac).source roots input :=
  rfl

/-- The key bytes of the interpreted material at a handle's chain are the bytes of the handle's first-key chain. -/
theorem key_handle (sharedTag : RootOutput) (hmac : HmacSha512) {Atom : Type} (roots : Atom → RatchetChain)
    (input : Chain Atom) :
    (⟨(interpretedStep (execute hmac) (chainOf (taggedSetup sharedTag hmac).source roots input)).material.key.bytes⟩ :
        RatchetChain) =
      chainOf (taggedSetup sharedTag hmac).source roots (.first input) :=
  rfl

/-- The interpreted next chain at a handle's chain is the handle's next chain. -/
theorem step_handle (sharedTag : RootOutput) (hmac : HmacSha512) {Atom : Type} (roots : Atom → RatchetChain)
    (input : Chain Atom) :
    step (execute hmac) (chainOf (taggedSetup sharedTag hmac).source roots input) =
      chainOf (taggedSetup sharedTag hmac).source roots (.next input) :=
  rfl

/-- Iterating the interpreted step from a handle's chain walks the handle's lineage positions. -/
theorem iterate_handle (sharedTag : RootOutput) (hmac : HmacSha512) {Atom : Type} (roots : Atom → RatchetChain)
    (input : Chain Atom) (offset : Nat) :
    (step (execute hmac))^[offset] (chainOf (taggedSetup sharedTag hmac).source roots input) =
      chainOf (taggedSetup sharedTag hmac).source roots (inputAt input offset) := by
  induction offset with
  | zero => rfl
  | succ offset ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem inputAt_add {Atom : Type} (origin : Chain Atom) (position offset : Nat) :
    inputAt (inputAt origin position) offset = inputAt origin (position + offset) := by
  induction offset with
  | zero => rfl
  | succ offset ih =>
    change Chain.next (inputAt (inputAt origin position) offset) = Chain.next (inputAt origin (position + offset))
    rw [ih]

/-- Iterating the interpreted step from a send input's chain reaches the send input `offset` positions later. -/
theorem iterate_send (sharedTag : RootOutput) (hmac : HmacSha512) (birth : Birth) (position offset : Nat) :
    (step (execute hmac))^[offset] (chainOf (taggedSetup sharedTag hmac).source id (sendInput birth position)) =
      chainOf (taggedSetup sharedTag hmac).source id (sendInput birth (position + offset)) := by
  rw [iterate_handle]
  exact congrArg _ (inputAt_add _ position offset)

/-- The relative message key `offset` steps along a send input's chain is the material of the send input `offset` positions later. -/
theorem keyAt_send (sharedTag : RootOutput) (hmac : HmacSha512) (birth : Birth) (position offset : Nat) :
    keyAt (execute hmac) (chainOf (taggedSetup sharedTag hmac).source id (sendInput birth position)) offset =
      materialOf (taggedSetup sharedTag hmac).source id (sendInput birth (position + offset)) := by
  unfold keyAt
  rw [iterate_send]
  rfl

/-- The interpreted material at the tested send input has key bytes that are blocked by the witness of that tested send. -/
theorem tested_key_blocked (sharedTag : RootOutput) (hmac : HmacSha512) (birth : Birth) (position : Nat) :
    (⟨(interpretedStep (execute hmac)
        (chainOf (taggedSetup sharedTag hmac).source id (sendInput birth position))).material.key.bytes⟩ : RatchetChain) ∈
      RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked (taggedSetup sharedTag hmac).source birth position := by
  rw [key_handle]
  apply RegistrationNativePlatformPublicAdapterLiveFsWitness.forbidden_subset
  unfold RawCtxLiveLineage.forbidden
  exact List.mem_map_of_mem (RawCtxLiveLineage.self_mem _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.material_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.material_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.key_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.key_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.step_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.step_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.iterate_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.iterate_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.iterate_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.iterate_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.keyAt_send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.keyAt_send

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.tested_key_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKey.tested_key_blocked
