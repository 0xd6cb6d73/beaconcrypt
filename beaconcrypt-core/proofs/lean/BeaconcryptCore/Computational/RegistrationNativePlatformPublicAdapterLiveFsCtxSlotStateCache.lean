-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotState

/-! Every current and historical cache cut keeps only addresses already present in the actual source cache. Extending that cache with the same answers therefore preserves every reconstructed old counter, passive callback marker, native field and root receipt. These local frame invariants are initialized and preserved by the actual compiler, rather than supplied at its final endpoint. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
namespace Cache

/-- Every address retained by a snapshot is already present in the current authoritative cache. -/
def Present (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache) : Prop :=
  ∀ query, cut key query = true → (cache query).isSome = true

/-- An exact current domain contains only actual present answers. -/
theorem domain_present (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache)
    (domain : Domain key cut cache) : Present key cut cache :=
  fun query retained => (domain query).mp retained

/-- The actual empty snapshot has no retained addresses in any later cache. -/
theorem empty_present (key : CtxKey) (cache : CtxRO.QueryCache) : Present key empty cache := by
  intro query retained
  cases retained

/-- Same-answer cache extension preserves every already reached snapshot address. -/
theorem present_mono (key : CtxKey) (cut : Cut) (before after : CtxRO.QueryCache)
    (present : Present key cut before) (extension : before ≤ after) : Present key cut after := by
  intro query retained
  have old := present query retained
  cases found : before query with
  | none => simp only [found, Option.isSome_none, Bool.false_eq_true] at old
  | some digest => simp only [extension found, Option.isSome_some]

/-- A real newly reached address extends snapshot presence without an address-injectivity assumption. -/
theorem present_touch (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache)
    (address : CtxKey → CtxRO.Domain) (present : Present key cut cache)
    (cached : (cache (address key)).isSome = true) : Present key (touch cut address) cache := by
  intro query retained
  simp only [touch, Bool.or_eq_true, decide_eq_true_eq] at retained
  rcases retained with same | old
  · subst query
    exact cached
  · exact present query old

/-- Same-answer extension restores every coordinate of an already reached snapshot exactly. -/
theorem restrict_present_extension (key : CtxKey) (cut : Cut) (before after : CtxRO.QueryCache)
    (present : Present key cut before) (extension : before ≤ after) :
    restrict key cut before = restrict key cut after := by
  apply QueryCache.ext
  intro query
  by_cases retained : cut key query = true
  · have old := present query retained
    cases found : before query with
    | none => simp only [found, Option.isSome_none, Bool.false_eq_true] at old
    | some digest =>
        simpa only [restrict, QueryCache.ofFn, retained, ite_true, found] using (extension found).symm
  · simp only [restrict, QueryCache.ofFn, retained, Bool.false_eq_true, ite_false]

end Cache

/-- Source cache growth preserves complete old record fields, including both original count functions. -/
theorem project_record_cache {n : Nat} (key : CtxKey) (before after : CtxRO.QueryCache)
    (state : RecordState n) (present : Cache.Present key state.primitive.2 before)
    (extension : before ≤ after) : projectRecord key before state = projectRecord key after state := by
  simp only [projectRecord, Cache.restrict_present_extension key state.primitive.2 before after present extension]

/-- Complete native restoration also preserves private counters and passive markers against their own cut. -/
theorem project_native_cache {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (before after : CtxRO.QueryCache) (state : Native n source P)
    (present : Cache.Present key state.server.world.world.primitive.2 before)
    (extension : before ≤ after) : projectNative key before state = projectNative key after state := by
  simp only [projectNative, projectEnvironment,
    Cache.restrict_present_extension key state.server.world.world.primitive.2 before after present extension,
    project_record_cache key before after state.server.world.world present extension]

/-- Each permanent root receipt preserves its entire own old native/provider state. -/
theorem project_read_cache {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (before after : CtxRO.QueryCache) (entry : WordRead n source P KemSK)
    (present : Cache.Present key entry.before.1.server.world.world.primitive.2 before)
    (extension : before ≤ after) : projectRead key before entry = projectRead key after entry := by
  simp only [projectRead, project_native_cache key before after entry.before.1 present extension]

/-- The actual current world and every chronological root receipt retain only already reached cache addresses. -/
def StateCaches {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache) (state : State n source P KemSK) : Prop :=
  Cache.Present key state.1.1.server.world.world.primitive.2 cache ∧
    ∀ entry ∈ state.1.2.2, Cache.Present key entry.before.1.server.world.world.primitive.2 cache

/-- Actual source cache extension preserves every current and historical cache-presence invariant. -/
theorem state_caches_mono {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (before after : CtxRO.QueryCache) (state : State n source P KemSK)
    (present : StateCaches key before state) (extension : before ≤ after) : StateCaches key after state :=
  ⟨Cache.present_mono key _ before after present.1 extension,
    fun entry member => Cache.present_mono key _ before after (present.2 entry member) extension⟩

/-- Complete original Word restoration is unchanged by later same-answer source cache growth. -/
theorem project_state_cache {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (before after : CtxRO.QueryCache) (state : State n source P KemSK)
    (present : StateCaches key before state) (extension : before ≤ after) :
    projectState key before state = projectState key after state := by
  have native := project_native_cache key before after state.1.1 present.1 extension
  have history : state.1.2.2.map (projectRead key before) = state.1.2.2.map (projectRead key after) := by
    apply List.map_congr_left
    intro entry member
    exact project_read_cache key before after entry (present.2 entry member) extension
  simp only [projectState, projectWord, native, history]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Present' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.domain_present' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.domain_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty_present' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_touch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_touch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_present_extension' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_present_extension

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_record_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_record_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_native_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_native_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_read_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_read_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.StateCaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.StateCaches

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.state_caches_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.state_caches_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_state_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_state_cache

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_state_cache includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_native_cache,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.project_read_cache]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.state_caches_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.present_mono]
