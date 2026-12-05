-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedOwner
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting
/-! The actual Beacon phase guard and whole-owner callback preserve the consumed first receive position. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
variable {S : Type}
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
variable (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
variable (kdf : ∀ request before reply after,
  (reply, after) ∈ support ((impl (.inl request)).run before) →
  reply = RawCtxSourceHkdf.response source.crypto request)
def BeaconConsumed (origins : RatchetChain × RatchetChain) (before : PqxdhRecordLiftBeacon.State) : Prop :=
  match before.phase with
  | .inactive _ => True
  | .established _ kernel => FirstConsumed source.crypto origins.1 origins.2 kernel

include kdf in
/-- The literal phase-guarded Beacon handler preserves the same root through every actual send/raw receive; inactive owners have no invented kernel. -/
theorem beacon_callback_consumed (decode : RawCtxReceive.FrameDecoder) (origins : RatchetChain × RatchetChain)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : PqxdhRecordLiftBeacon.State) (primitive : S)
    (invariant : BeaconConsumed source origins before)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × PqxdhRecordLiftBeacon.State) × S)
    (supported : result ∈ support ((simulateQ impl ((PqxdhRecordLiftBeacon.handler decode query).run before)).run primitive)) :
    BeaconConsumed source origins result.1.2 := by
  cases phase : before.phase with
  | inactive tag =>
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_pure] at supported
    change result ∈ support (pure (PqxdhRecordLiftBeacon.rejected query before, primitive) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    subst result
    cases query <;> simp [BeaconConsumed, PqxdhRecordLiftBeacon.rejected, phase]
  | established shell kernel =>
    have positioned : FirstConsumed source.crypto origins.1 origins.2 kernel := by
      simpa only [BeaconConsumed, phase] using invariant
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_bind, simulateQ_pure] at supported
    change result ∈ support ((do
      let updated ← (simulateQ impl ((RawCtxMixedOwner.ownerImpl shell.identityKeyId decode query).run
        ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩,
          before.rawAttempts⟩)).run primitive
      pure ((updated.1.1, (⟨.established shell updated.1.2.owner.kernel, updated.1.2.rawAttempts⟩ : PqxdhRecordLiftBeacon.State)), updated.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨updated, called, rfl⟩ := supported
    exact owner_interpreted_zero source impl kdf
      origins.1 origins.2 shell.identityKeyId decode query
      ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩, before.rawAttempts⟩
      primitive positioned updated called


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconConsumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.beacon_callback_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.beacon_callback_consumed
