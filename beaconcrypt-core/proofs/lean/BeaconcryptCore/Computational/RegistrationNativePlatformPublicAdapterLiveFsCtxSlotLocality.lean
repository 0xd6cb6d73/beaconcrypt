-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotStateCache

/-! Source-only coordinates depend only on their already retained cache addresses. This local invariant lets a growing current cache cut retain the exact old passive markers and private counters, while historical snapshots retain their own cuts. It is derived from cold constants and actual callback updates inside the compiler. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache
open CtxRomAuth

/-- Every address in an older cut remains retained by the later cut. -/
def Below (key : CtxKey) (before after : Cut) : Prop :=
  ∀ query, before key query = true → after key query = true

/-- An unchanged cut retains every one of its addresses. -/
theorem below_refl (key : CtxKey) (cut : Cut) : Below key cut cut := fun _ retained => retained

/-- Actual prefix growth composes without any address distinction requirement. -/
theorem below_trans (key : CtxKey) (first second third : Cut)
    (one : Below key first second) (two : Below key second third) : Below key first third :=
  fun query retained => two query (one query retained)

/-- Touching an actual serialized address retains the entire previous cut. -/
theorem below_touch (key : CtxKey) (cut : Cut) (address : CtxKey → CtxRO.Domain) :
    Below key cut (touch cut address) := by
  intro query retained
  simp only [touch, retained, Bool.or_true]

/-- Restricting to a larger current cut cannot change any coordinate retained by an older cut. -/
theorem restrict_below (key : CtxKey) (before after : Cut) (cache : CtxRO.QueryCache)
    (below : Below key before after) : restrict key before (restrict key after cache) = restrict key before cache := by
  apply QueryCache.ext
  intro query
  by_cases retained : before key query = true
  · simp only [restrict, QueryCache.ofFn, retained, below query retained, ite_true]
  · simp only [restrict, QueryCache.ofFn, retained, Bool.false_eq_true, ite_false]

/-- A represented original field reads only addresses already retained by its own current cut. -/
def SourceLocal {A : Type} (key : CtxKey) (cut : Cut) (field : SourceValue A) : Prop :=
  ∀ cache, field key cache = field key (restrict key cut cache)

/-- Original cold field values read no cache at all. -/
theorem local_constant {A : Type} (key : CtxKey) (cut : Cut) (value : CtxKey → A) :
    SourceLocal key cut (fun key _ => value key) := fun _ => rfl

/-- Pure original field updates preserve dependence on the same already retained addresses. -/
theorem local_post {A B : Type} (key : CtxKey) (cut : Cut) (field : SourceValue A)
    (post : CtxKey → A → B) (held : SourceLocal key cut field) :
    SourceLocal key cut (fun key cache => post key (field key cache)) :=
  fun cache => congrArg (post key) (held cache)

/-- Combining complete original fields preserves both coordinates' local cache dependence. -/
theorem local_pair {A B : Type} (key : CtxKey) (cut : Cut) (first : SourceValue A) (second : SourceValue B)
    (one : SourceLocal key cut first) (two : SourceLocal key cut second) :
    SourceLocal key cut (fun key cache => (first key cache, second key cache)) :=
  fun cache => Prod.ext (one cache) (two cache)

/-- Cache-cut growth preserves every original coordinate that was already local before the query. -/
theorem local_mono {A : Type} (key : CtxKey) (before after : Cut) (field : SourceValue A)
    (below : Below key before after) (held : SourceLocal key before field) : SourceLocal key after field := by
  intro cache
  calc
    field key cache = field key (restrict key before cache) := held cache
    _ = field key (restrict key before (restrict key after cache)) :=
      congrArg (field key) (restrict_below key before after cache below).symm
    _ = field key (restrict key after cache) := (held (restrict key after cache)).symm

/-- Explicit old-cut source reconstruction is automatically local at every later current cut. -/
theorem local_restrict {A : Type} (key : CtxKey) (before after : Cut) (field : SourceValue A)
    (below : Below key before after) :
    SourceLocal key after (fun key cache => field key (restrict key before cache)) := by
  intro cache
  exact congrArg (field key) (restrict_below key before after cache below).symm

/-- A reached actual hash answer can be read from its retained address without consulting later new entries. -/
theorem local_lookup (key : CtxKey) (cut : Cut) (address : CtxKey → CtxRO.Domain)
    (retained : cut key (address key) = true) :
    SourceLocal (A := Option CtxDigest) key cut (fun key cache => cache (address key)) := by
  intro cache
  simp only [restrict, QueryCache.ofFn, retained, ite_true]

/-- Same-answer source cache growth cannot change a field whose old exact domain already contains its dependencies. -/
theorem local_extension {A : Type} (key : CtxKey) (cut : Cut) (field : SourceValue A)
    (before after : CtxRO.QueryCache) (domain : Domain key cut before)
    (extension : before ≤ after) (held : SourceLocal key cut field) : field key after = field key before :=
  (held after).trans (congrArg (field key) (restrict_extension key cut before after domain extension))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Below' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.Below

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_touch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.below_touch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_below' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_below

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.SourceLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.SourceLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_constant' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_constant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_pair' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_pair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_restrict' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_restrict

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_extension' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_extension

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_mono includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_below]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_extension includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.restrict_extension]
