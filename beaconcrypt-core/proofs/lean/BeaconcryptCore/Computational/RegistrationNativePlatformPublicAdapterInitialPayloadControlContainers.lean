-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
/-! Concrete functional source container leaves for the eligibility control. Replay reservations succeed and peer reservations deliberately refuse, so an eventual admitted challenge can keep its frozen pre-Build eligibility while Build returns failure. Entry insertion and mutable lookup still have exact whole-map semantics on every unused source branch. This module alone asserts no reachable challenge. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
variable {K V S A Q : Type}

noncomputable def setLookup (before : K → Bool) (query : Q) : Bool := by
  classical
  exact if same : Q = K then before (cast same query) else false

noncomputable def mapLookup (before : K → Option V) (query : Q) : Option V := by
  classical
  exact if same : Q = K then before (cast same query) else none

noncomputable def setPut (before : K → Bool) (key : K) : Bool × (K → Bool) := by
  classical
  exact (!before key, Function.update before key true)

def back (entry : hashbrown.map.Entry K V S A) : K → Option V := match entry with
  | .Occupied (before, _, _) => before
  | .Vacant (before, _) => before

def entry (before : K → Option V) (key : K) :
    hashbrown.map.Entry K V S A × (hashbrown.map.Entry K V S A → (K → Option V)) :=
  match before key with
  | none => (.Vacant (before, key), back)
  | some value => (.Occupied (before, key, value), back)

noncomputable def vacantPut (vacant : (K → Option V) × K) (value : V) : V × (V → (K → Option V) × K) := by
  classical
  exact (value, fun changed => (Function.update vacant.1 vacant.2 (some changed), vacant.2))

@[instance_reducible] noncomputable def containers : PublicWrapperPlatform.ContainerOperations where
  arrayHash _ _ := ⟨fun _ _ state => .ok state⟩
  hasher := ⟨fun _ => .ok 0#u64, fun state _ => .ok state⟩
  setContains _ _ _ _ _ _ before query := .ok (setLookup before query)
  setReserve _ _ _ _ before _ := .ok (.Ok (), before)
  setInsert _ _ _ _ before key := .ok (setPut before key)
  mapContains _ _ _ _ _ _ before query := .ok (mapLookup before query).isSome
  mapReserve _ _ _ _ before _ := .ok (.Err (), before)
  mapEntry _ _ _ _ before key := .ok (entry before key)
  vacantInsert _ _ _ vacant value := .ok (vacantPut vacant value)

noncomputable def mapBack (before : K → Option V) (query : Q) (replacement : Option V) : K → Option V := by
  classical
  exact if same : Q = K then Function.update before (cast same query) replacement else before

@[instance_reducible] noncomputable def lookup : AdapterPublicOrdinaryPlatform.LookupOperations where
  get _ _ _ _ _ _ before query := .ok (mapLookup before query)
  getMut _ _ _ _ _ _ before query := .ok (mapLookup before query, mapBack before query)

/-- Same-type source replay lookup reads the exact retained logical bit. -/
theorem set_lookup (before : K → Bool) (key : K) : setLookup before key = before key := by
  simp [setLookup]

/-- Same-type source peer lookup reads exactly one retained logical entry. -/
theorem map_lookup (before : K → Option V) (key : K) : mapLookup before key = before key := by
  simp [mapLookup]

/-- Concrete source replay insertion satisfies the original footprint and retains every prior registration identifier. -/
theorem replay_insert (before : AdapterPublicWrapperStorage.ReplaySet) (identifier : Std.Array U8 64#usize) :
    AdapterPublicWrapperStorage.ReplayInsert views before identifier (setPut before identifier) := by
  classical
  refine ⟨rfl, ?_⟩
  intro query
  by_cases same : query = identifier
  · subst query; simp [views, setPut]
  · simp [views, setPut, same]

/-- Source entry lookup preserves the entire peer map on both occupied and vacant paths. -/
theorem peer_entry (before : AdapterPublicWrapperStorage.PeerMap) (identifier : U64) :
    AdapterPublicWrapperStorage.PeerEntry views before identifier (entry before identifier) := by
  cases found : before identifier <;> exact ⟨by simp [views, entry, found], fun _ => by simp [views, entry, found, back]⟩

/-- Even unused source insertion branches retain the exact one-key native map update law. -/
theorem vacant_insert (before : AdapterPublicWrapperStorage.PeerMap) (identifier : U64)
    (value : AdapterPublicWrapperStorage.Remote ed.PublicKey) :
    AdapterPublicWrapperStorage.VacantInsert views before identifier back value (vacantPut (before, identifier) value) := by
  refine ⟨rfl, ?_⟩
  intro changed query
  by_cases same : query = identifier <;> simp [views, vacantPut, back, same]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.set_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.set_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.map_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.map_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.replay_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.replay_insert

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.peer_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.peer_entry

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.vacant_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.vacant_insert
