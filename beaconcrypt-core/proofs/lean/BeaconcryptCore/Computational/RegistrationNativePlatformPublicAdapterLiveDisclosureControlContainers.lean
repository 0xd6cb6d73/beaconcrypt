-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
/-! A separate successful collection dictionary for the live-disclosure control retains the old concrete map/set representation and exact entry/lens laws. Both replay and peer reservation succeed with unchanged logical contents; actual insertion remains a one-key update. This does not assert reachability, freshness or security of a complete initialized run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers
attribute [local instance] material platform allocator ed lookup

@[instance_reducible] noncomputable def containers : PublicWrapperPlatform.ContainerOperations :=
  { RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers with
    mapReserve := fun _ _ _ _ before _ => .ok (.Ok (), before) }

attribute [local instance] containers

@[instance_reducible] noncomputable def originalContainers : AdapterPublicWrapperRequestMonad.ContainerOperations
    (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) where
  setContains eq hash build alloc queryHash equivalent before query := ⟨pure (containers.setContains eq hash build alloc queryHash equivalent before query)⟩
  setReserve eq hash build alloc before width := ⟨pure (containers.setReserve eq hash build alloc before width)⟩
  setInsert eq hash build alloc before key := ⟨pure (containers.setInsert eq hash build alloc before key)⟩
  mapContains eq hash build alloc queryHash equivalent before query := ⟨pure (containers.mapContains eq hash build alloc queryHash equivalent before query)⟩
  mapReserve eq hash build alloc before width := ⟨pure (containers.mapReserve eq hash build alloc before width)⟩
  mapEntry eq hash build alloc before key := ⟨pure (containers.mapEntry eq hash build alloc before key)⟩
  vacantInsert alloc hash build before value := ⟨pure (containers.vacantInsert alloc hash build before value)⟩

attribute [local instance] originalContainers

/-- Successful peer reservation retains the complete incoming map before actual source insertion. -/
def peerAllocate (before : AdapterPublicWrapperStorage.PeerMap) :
    StateT Unit ProbComp AdapterPublicServerBuildPrefix.AllocationReply := pure (.Ok (), before)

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

noncomputable def installer (hmac : PqxdhSecretInputKdf.HmacSha512) (self : beaconcrypt_public_wrapper.server.Server)
    (pending : peer.PeerInsert (alloc.vec.Vec U8)) (publicKey : ed.PublicKey) :
    letI : PublicWrapperPlatform.LocalOperations := RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal hmac
    AdapterPublicServerInstallFunctional.Standard (m := StateT Unit ProbComp) views self pending publicKey := by
  letI : PublicWrapperPlatform.LocalOperations := RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations.localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal hmac
  exact {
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
  }
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.back_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.back_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.lens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.lens

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.installer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.installer
