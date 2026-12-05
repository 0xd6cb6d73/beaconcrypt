-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
/-! Source collection contracts for the initialized control retain complete logical contents on reservation, lookup and installation paths. Peer reservation deliberately rejects, while the independent installer still satisfies its exact entry and one-key lens contract. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
attribute [local instance] material platform allocator ed cryptography localOperations containers lookup originalContainers

/-- A source allocation refusal preserves the entire incoming peer map. -/
def peerAllocate (before : AdapterPublicWrapperStorage.PeerMap) :
    StateT Unit ProbComp AdapterPublicServerBuildPrefix.AllocationReply := pure (.Err (), before)

def replayAllocate (before : AdapterPublicWrapperStorage.ReplaySet) :
    StateT Unit ProbComp AdapterPublicServerReservationNative.AllocationReply := pure (.Ok (), before)

/-- Mutable source peer lookup replaces exactly one queried entry. -/
theorem back_same (before : AdapterPublicWrapperStorage.PeerMap) (key : U64)
    (changed : Option (AdapterPublicWrapperStorage.Remote ed.PublicKey)) :
    mapBack before key changed = Function.update before key changed := by
  unfold mapBack
  rw [dite_eq_left rfl]
  funext query
  by_cases same : query = key <;> simp [Function.update, same]

/-- The standard mutable lens holds independently of whether Build's reservation admitted. -/
theorem lens (before : AdapterPublicWrapperStorage.PeerMap) (key : U64)
    (changed : Option (AdapterPublicWrapperStorage.Remote ed.PublicKey)) (query : U64) :
    views.peer (mapBack before key changed) query = if query = key then changed else views.peer before query := by
  classical
  rw [back_same]
  by_cases same : query = key <;> simp [views, same]

noncomputable def installer (self : beaconcrypt_public_wrapper.server.Server)
    (pending : peer.PeerInsert (alloc.vec.Vec U8)) (publicKey : ed.PublicKey) :
    AdapterPublicServerInstallFunctional.Standard (m := StateT Unit ProbComp) views self pending publicKey where
  entryReply := entry self.known_ids pending.peer.binding.assigned_key_id
  entryNormal := rfl
  entryFootprint := peer_entry self.known_ids pending.peer.binding.assigned_key_id
  insertNormal := by
    intro vacant selectedBack same
    cases present : self.known_ids pending.peer.binding.assigned_key_id with
    | some value =>
      simp only [entry, present, Prod.mk.injEq, reduceCtorEq, false_and] at same
    | none =>
      simp only [entry, present, Prod.mk.injEq, hashbrown.map.Entry.Vacant.injEq] at same
      rcases same with ⟨left, right⟩
      subst vacant
      subst selectedBack
      exact ⟨vacantPut (self.known_ids, pending.peer.binding.assigned_key_id)
          (AdapterPublicServerInstall.remote pending publicKey), rfl,
        vacant_insert self.known_ids pending.peer.binding.assigned_key_id
          (AdapterPublicServerInstall.remote pending publicKey)⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections.back_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections.back_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections.lens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections.lens

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections.installer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections.installer
