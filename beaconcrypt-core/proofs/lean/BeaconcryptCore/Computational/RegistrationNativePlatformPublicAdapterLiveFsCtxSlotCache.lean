-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotKnown

/-! A symbolic cache domain records which existing ROM addresses belong to a native snapshot. Its formal key parameter is interpreted only on the source side. Restricting a later extended authoritative cache recovers every old answer exactly, including hashes reached by failed openings and aliased inputs. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
namespace Cache
open CtxRomAuth

/-- A source cache domain expressed in a formal selected key, without its unavailable value. -/
abbrev Cut := CtxKey → CtxRO.Domain → Bool

/-- No source hash query has occurred at the cold cache. -/
def empty : Cut := fun _ _ => false

/-- Record an actual hash address expression; equal addresses share the same cache entry. -/
def touch (before : Cut) (address : CtxKey → CtxRO.Domain) : Cut :=
  fun key query => decide (query = address key) || before key query

/-- Source interpretation restores just the answers belonging to this exact snapshot. -/
def restrict (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache) : CtxRO.QueryCache :=
  QueryCache.ofFn fun query => if cut key query then cache query else none

/-- The symbolic domain agrees exactly with the actual source cache's present entries. -/
def Domain (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache) : Prop :=
  ∀ query, cut key query = true ↔ (cache query).isSome = true

/-- The original initial cache has exactly the empty symbolic domain. -/
theorem empty_domain (key : CtxKey) : Domain key empty ∅ := by
  intro query
  rfl

/-- The cold snapshot stays empty even when the current authoritative cache has grown. -/
theorem restrict_empty (key : CtxKey) (cache : CtxRO.QueryCache) : restrict key empty cache = ∅ := by
  rfl

/-- An older exact cache domain recovers its entire old cache from every extension. -/
theorem restrict_extension (key : CtxKey) (cut : Cut) (before after : CtxRO.QueryCache)
    (domain : Domain key cut before) (extension : before ≤ after) :
    restrict key cut after = before := by
  apply QueryCache.ext
  intro query
  have observed := domain query
  cases prior : before query <;> simp only [prior, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, iff_false, iff_true, Bool.not_eq_true] at observed
  case none => simp only [restrict, QueryCache.ofFn, observed, Bool.false_eq_true, ite_false]
  case some value =>
    simpa only [restrict, QueryCache.ofFn, observed, ite_true] using extension prior

/-- The current exact domain recovers the entire authoritative cache itself. -/
theorem restrict_current (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache)
    (domain : Domain key cut cache) : restrict key cut cache = cache :=
  restrict_extension key cut cache cache domain le_rfl

/-- A reached cache insertion updates only its actual serialized address in the symbolic domain. -/
theorem domain_touch (key : CtxKey) (cut : Cut) (cache : CtxRO.QueryCache)
    (address : CtxKey → CtxRO.Domain) (answer : CtxRO.Range (address key))
    (domain : Domain key cut cache) :
    Domain key (touch cut address) (cache.cacheQuery (address key) answer) := by
  intro query
  by_cases same : query = address key
  · subst query
    simp [touch, QueryCache.cacheQuery, QueryCache.ofFn]
  · simpa [touch, QueryCache.cacheQuery, QueryCache.ofFn, same] using domain query

end Cache
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_current' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_current

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.domain_touch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.domain_touch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Cut' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Cut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.touch' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.touch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Domain' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty_domain' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty_domain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_empty

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict excludes [
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_current includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension]
