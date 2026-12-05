-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowCore
import BeaconcryptCore.Computational.RegistrationNativeHiddenAllocationCore
import BeaconcryptCore.Computational.RegistrationNativeWorldOwnerFrame
/-! Owner alignment of the route-A' World client: the generic frame.

The joint invariant of the per-query commutation contains `LaterDisclosureWorldInterpreter.OwnersAligned`: the Beacon owner table of the entry state has as many owners as the shared record World, and the owner at position `i` records `i` as its World owner. This module reduces the preservation of that alignment by an environment computation to two local facts.

* `aligned_iff`: alignment says exactly that the list of recorded World owner indices (`ownerIndices`) is `List.range` of the World owner count.
* The World owner count changes only through the `.appendOwner` capability (`effects_length`, `append_owner`); a World run of an environment program whose queries all have allocation delta zero (`Frozen`, i.e. `RegistrationNativeHiddenAllocationProtocol.effectDelta`) keeps the owner count (`run_length`).
* `Keeps key j`: on every reached outcome of the environment computation `j` the key of the state is unchanged, and every query of `j` has allocation delta zero. It is closed under `pure`, `bind`, `map`, simulation by leafwise kept handlers, World-free local computations with coins (`liftLocal`), lifted frozen programs and lens zooms.
* `frame_aligned`: a computation that keeps `ownerIndices` keeps the alignment against every World. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativeHiddenAllocationProtocol (effectDelta capabilityDelta)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env OwnersAligned coins liftLocal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World jointRun)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-! ## Alignment as an index list -/

/-- The World owner indices recorded by the Beacon owner table, in table order. -/
def ownerIndices (e : State n mlSource KemSK P) : List Nat := e.beacons.map (·.worldOwner)

/-- Owner alignment says that the recorded World owner indices are `0, 1, …` up to the World owner count. -/
theorem aligned_iff (e : State n mlSource KemSK P) (w : World n) :
    OwnersAligned e w ↔ ownerIndices e = List.range w.owners.length := by
  constructor
  · rintro ⟨length, indexed⟩
    apply List.ext_getElem
    · simp [ownerIndices, length]
    · intro index below _
      simp only [ownerIndices, List.getElem_map, List.getElem_range]
      exact indexed index _ (List.getElem?_eq_getElem _)
  · intro same
    refine ⟨?_, ?_⟩
    · simpa [ownerIndices] using congrArg List.length same
    · intro index owner found
      have length : e.beacons.length = w.owners.length := by simpa [ownerIndices] using congrArg List.length same
      have below : index < w.owners.length := length ▸ (List.getElem?_eq_some_iff.mp found).1
      have entry := congrArg (·[index]?) same
      simpa [ownerIndices, found, below] using entry

/-! ## The World owner count -/

/-- An environment request that allocates no World owner (allocation delta zero: everything except `.appendOwner`). -/
def Frozen (query : (EnvEffects n).Domain) : Prop := effectDelta query = 0

/-- A hidden kernel resolution leaves the World owner list unchanged. -/
private theorem resolve_owners (role : PqxdhRecordLiftInterface.Role) (ref : PqxdhRecordLiftInterface.KernelRef n) (c : World n)
    (r : _ × World n) (reached : r ∈ support ((PqxdhRecordLiftWorld.resolve role ref).run c)) : r.2.owners = c.owners := by
  cases ref with
  | known kernel =>
      simp only [PqxdhRecordLiftWorld.resolve, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      rfl
  | hidden slot =>
      simp only [PqxdhRecordLiftWorld.resolve, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
      obtain ⟨inner, called, returned⟩ := reached
      subst returned
      exact RegistrationNativeWorldOwnerFrame.sampled_owners _ c inner called

/-- Marking a used hidden role leaves the World owner list unchanged. -/
private theorem markUsed_owners (c : World n) (role : PqxdhRecordLiftInterface.Role) (ref : PqxdhRecordLiftInterface.KernelRef n) :
    (PqxdhRecordLiftWorld.markUsed c role ref).owners = c.owners := by
  cases ref <;> rfl

/-- Every World capability other than `.appendOwner` keeps the World owner count. -/
private theorem capability_length (request : (PqxdhRecordLiftInterface.CapabilitySpec n).Domain) (frozen : capabilityDelta request = 0)
    (c : World n) :
    ∀ r ∈ support ((PqxdhRecordLiftWorld.capability request).run c), r.2.owners.length = c.owners.length := by
  intro r reached
  cases request with
  | peerPresent keyId =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      rfl
  | ownerPresent owner =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      rfl
  | appendOwner sender identity phase => exact absurd frozen (by simp [capabilityDelta])
  | advanceOwner owner phase =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run] at reached
      split at reached
      · split at reached
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          subst reached
          simp only [List.length_set]
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          subst reached
          rfl
      · simp only [support_pure, Set.mem_singleton_iff] at reached
        subst reached
        rfl
  | installServer keyId binding ref =>
      simp only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.installServer, StateT.run] at reached
      split at reached
      · simp only [support_pure, Set.mem_singleton_iff] at reached
        subst reached
        rfl
      · split at reached
        · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
          obtain ⟨resolved, called, returned⟩ := reached
          subst returned
          change (PqxdhRecordLiftWorld.markUsed resolved.2 .server ref).owners.length = c.owners.length
          rw [markUsed_owners, resolve_owners .server ref c resolved called]
        · simp only [support_pure, Set.mem_singleton_iff] at reached
          subst reached
          rfl
  | installBeacon owner shell ref =>
      simp only [PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.installBeacon, StateT.run] at reached
      split at reached
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
        obtain ⟨resolved, _called, returned⟩ := reached
        subst returned
        simp only [List.length_set]
      · simp only [support_pure, Set.mem_singleton_iff] at reached
        subst reached
        rfl
  | hash bytes =>
      simp only [PqxdhRecordLiftWorld.capability, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
      obtain ⟨inner, called, returned⟩ := reached
      subst returned
      exact congrArg List.length (RegistrationNativeWorldOwnerFrame.sampled_owners _ c inner called)

/-- A frozen environment request keeps the World owner count. -/
theorem effects_length (query : (EnvEffects n).Domain) (frozen : Frozen query) (w : World n) :
    ∀ r ∈ support ((PqxdhRecordLiftWorld.effects query).run w), r.2.owners.length = w.owners.length := by
  intro r reached
  rcases query with coin | request
  · rw [RegistrationNativeWorldOwnerFrame.coin_owners coin w r reached]
  · exact capability_length request frozen (PqxdhRecordLiftWorld.chargeEffect (.inr request) w) r reached

/-- The `.appendOwner` capability answers the current World owner count and appends exactly one owner. -/
theorem append_owner (sender : U64) (identity : RawCtxServerRouting.Identity) (phase : PqxdhRecordLiftInterface.InactivePhase)
    (w : World n) :
    ∀ r ∈ support ((PqxdhRecordLiftWorld.effects (.inr (.appendOwner sender identity phase))).run w),
      r.1 = w.owners.length ∧ r.2.owners.length = w.owners.length + 1 := by
  intro r reached
  simp only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, StateT.run, support_pure,
    Set.mem_singleton_iff] at reached
  subst reached
  exact ⟨rfl, by simp [PqxdhRecordLiftWorld.chargeEffect]⟩

/-- A World run of an environment program whose queries are all frozen keeps the World owner count. -/
theorem run_length {α : Type} (work : Env n α) (frozen : work.AllQueriesSatisfy Frozen) (w : World n) :
    ∀ r ∈ support ((simulateQ PqxdhRecordLiftWorld.effects work).run w), r.2.owners.length = w.owners.length := by
  induction work using OracleComp.inductionOn generalizing w with
  | pure value =>
      intro r reached
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      rfl
  | query_bind query next ih =>
      obtain ⟨first, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp frozen
      intro r reached
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact (ih middle.1 (later middle.1) middle.2 r continued).trans (effects_length query first w middle called)

/-- The support of a simulation into oracle computations is contained in the support of the simulated program. -/
theorem simulate_support {κ τ α : Type} {spec : OracleSpec κ} {target : OracleSpec τ} (impl : QueryImpl spec (OracleComp target))
    (work : OracleComp spec α) : support (simulateQ impl work) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih =>
      intro x reached
      simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at reached
      obtain ⟨reply, _called, continued⟩ := reached
      rw [mem_support_bind_iff]
      exact ⟨reply, mem_support_query query reply, ih reply continued⟩

/-- The EnvEffects coins of a ProbComp computation are frozen. -/
theorem coins_frozen {α : Type} (work : ProbComp α) : (coins (n := n) work).AllQueriesSatisfy Frozen := by
  change (simulateQ (RegistrationWorldCoinCompiler.envCoin (n := n)) work).AllQueriesSatisfy Frozen
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr rfl) ih

/-! ## Kept environment computations -/

/-- An environment computation keeps a key of its state: every reached outcome has the key of the initial state, and every query is frozen. -/
def Keeps {σ α : Type} (key : σ → List Nat) (j : StateT σ (Env n) α) : Prop :=
  ∀ s, (∀ r ∈ support (j.run s), key r.2 = key s) ∧ (j.run s).AllQueriesSatisfy Frozen

/-- `pure` keeps every key. -/
theorem keeps_pure {σ α : Type} (key : σ → List Nat) (value : α) : Keeps (n := n) key (pure value : StateT σ (Env n) α) := by
  intro s
  refine ⟨fun r reached => ?_, allQueriesSatisfy_pure _ _⟩
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst reached
  rfl

/-- `bind` of kept computations is kept. -/
theorem keeps_bind {σ α β : Type} (key : σ → List Nat) (j : StateT σ (Env n) α) (k : α → StateT σ (Env n) β)
    (first : Keeps key j) (rest : ∀ value, Keeps key (k value)) : Keeps key (j >>= k) := by
  intro s
  refine ⟨fun r reached => ?_, ?_⟩
  · simp only [StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, called, continued⟩ := reached
    exact ((rest middle.1 middle.2).1 r continued).trans ((first s).1 middle called)
  · rw [StateT.run_bind]
    exact allQueriesSatisfy_bind (first s).2 (fun middle => (rest middle.1 middle.2).2)

/-- Mapping the reply of a kept computation keeps it kept. -/
theorem keeps_map {σ α β : Type} (key : σ → List Nat) (f : α → β) (j : StateT σ (Env n) α) (kept : Keeps key j) :
    Keeps key (f <$> j) := by
  rw [map_eq_bind_pure_comp]
  exact keeps_bind key j _ kept (fun value => keeps_pure key (f value))

/-- The simulation of any program by a leafwise kept handler is kept. -/
theorem keeps_simulate {σ κ α : Type} {spec : OracleSpec κ} (key : σ → List Nat) (impl : QueryImpl spec (StateT σ (Env n)))
    (steps : ∀ query, Keeps key (impl query)) (work : OracleComp spec α) : Keeps key (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact keeps_pure key value
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact keeps_bind key _ _ (steps query) ih

/-- A World-free local computation with EnvEffects coins is kept when the ProbComp computation keeps the key on its support. -/
theorem keeps_local {σ α : Type} (key : σ → List Nat) (work : StateT σ ProbComp α)
    (same : ∀ s, ∀ r ∈ support (work.run s), key r.2 = key s) : Keeps (n := n) key (liftLocal work) := by
  intro s
  exact ⟨fun r reached => same s r (simulate_support _ _ reached), coins_frozen _⟩

/-- A lifted environment program whose queries are frozen keeps every key. -/
theorem keeps_lift {σ α : Type} (key : σ → List Nat) (work : Env n α) (frozen : work.AllQueriesSatisfy Frozen) :
    Keeps key (StateT.lift work : StateT σ (Env n) α) := by
  intro s
  refine ⟨fun r reached => ?_, ?_⟩
  · simp only [StateT.run_lift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨_value, _called, returned⟩ := reached
    subst returned
    rfl
  · rw [StateT.run_lift]
    exact allQueriesSatisfy_bind frozen (fun _ => allQueriesSatisfy_pure _ _)

/-- A computation given as a state function with a frozen environment program is kept when every reached outcome keeps the key. -/
theorem keeps_of_run {σ α : Type} (key : σ → List Nat) (j : StateT σ (Env n) α)
    (same : ∀ s, ∀ r ∈ support (j.run s), key r.2 = key s) (frozen : ∀ s, (j.run s).AllQueriesSatisfy Frozen) : Keeps key j :=
  fun s => ⟨same s, frozen s⟩

/-- A computation on a part of a larger state, written back through a put, is kept when the part computation keeps the part key and the put and view respect the keys. -/
theorem keeps_zoom {σ τ α : Type} (key : σ → List Nat) (keyPart : τ → List Nat) (view : σ → τ) (put : σ → τ → σ)
    (put_key : ∀ s t, key (put s t) = keyPart t) (view_key : ∀ s, keyPart (view s) = key s)
    (j : StateT τ (Env n) α) (kept : Keeps keyPart j) :
    Keeps key (fun s => (fun r => (r.1, put s r.2)) <$> j.run (view s) : StateT σ (Env n) α) := by
  intro s
  refine ⟨fun r reached => ?_, ?_⟩
  · change r ∈ support ((fun r => (r.1, put s r.2)) <$> j.run (view s)) at reached
    rw [support_map] at reached
    obtain ⟨inner, called, returned⟩ := reached
    subst returned
    rw [put_key, (kept (view s)).1 inner called, view_key]
  · exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (kept (view s)).2

/-- An entry-state computation that keeps the recorded World owner indices keeps owner alignment against every World. -/
theorem frame_aligned {α : Type} (j : StateT (State n mlSource KemSK P) (Env n) α) (kept : Keeps ownerIndices j)
    (e : State n mlSource KemSK P) (w : World n) (aligned : OwnersAligned e w) :
    ∀ r ∈ support ((jointRun j).run (e, w)), OwnersAligned r.2.1 r.2.2 := by
  intro r reached
  change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects (j.run e)).run w) at reached
  rw [support_map] at reached
  obtain ⟨inner, called, returned⟩ := reached
  subst returned
  have reachedLocal : inner.1 ∈ support (j.run e) := by
    apply OracleComp.support_simulateQ_run'_subset PqxdhRecordLiftWorld.effects _ w
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst called
  rw [aligned_iff] at aligned ⊢
  rw [(kept e).1 inner.1 reachedLocal, aligned, run_length (j.run e) (kept e).2 w inner called]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.ownerIndices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.ownerIndices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.aligned_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.effects_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.effects_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.append_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.append_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.run_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.run_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coins_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coins_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_of_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_of_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_zoom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.keeps_zoom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.frame_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.frame_aligned
