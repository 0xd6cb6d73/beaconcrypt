-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCoordinates
/-! The private pinned cache and the chronological source-coordinate log determine the selected root constructor. Cache transitions preserve exact constructors, even when their interpreted root bytes coincide. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (freshOrdinal)

/-- The completed source log and pinned cache have identical domains, count and constructor classification. -/
structure CacheLog (index : Nat) (log : List Message) (cache : RootCacheH) : Prop where
  domain : ∀ coordinate, (cache.1 coordinate).isSome ↔ coordinate ∈ log
  counter : cache.2 = log.toFinset.card
  selected : ∀ coordinate handle, cache.1 coordinate = some handle →
    (handle = .root ↔ freshOrdinal coordinate log = index)

/-- The actual permanent handle trace supplies the log at an external completed-query boundary. -/
def CacheChronology (index : Nat) (state : StateH n source P KemSK) : Prop :=
  CacheLog index (labelsH state.1.2.2) state.2

theorem cacheLog_empty (index : Nat) : CacheLog index [] (∅, 0) := by
  constructor
  · intro coordinate
    simp
  · simp
  · intro coordinate handle found
    simp at found

/-- Repeated coordinates retain their first fresh ordinal and do not increment the cache counter. -/
theorem cacheLog_repeat (index : Nat) (log : List Message) (cache : RootCacheH)
    (prior : CacheLog index log cache) (coordinate : Message) (present : coordinate ∈ log) :
    CacheLog index (log ++ [coordinate]) cache := by
  have members : ∀ other, other ∈ log ++ [coordinate] ↔ other ∈ log := by
    intro other
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun cases => cases.elim id (fun same => same ▸ present), Or.inl⟩
  have finite : (log ++ [coordinate]).toFinset = log.toFinset := by
    ext other
    simpa only [List.mem_toFinset] using members other
  constructor
  · intro other
    rw [members]
    exact prior.domain other
  · simpa only [finite] using prior.counter
  · intro other handle found
    rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_stable other log [coordinate]
      ((prior.domain other).mp (by simp only [found, Option.isSome_some]))]
    exact prior.selected other handle found

/-- A fresh cache insertion uses the preceding distinct-coordinate count as its stable ordinal. -/
theorem cacheLog_insert (index : Nat) (log : List Message) (cache : RootCacheH)
    (prior : CacheLog index log cache) (coordinate : Message) (handle : Handle)
    (missing : cache.1 coordinate = none) (chosen : handle = .root ↔ cache.2 = index) :
    CacheLog index (log ++ [coordinate]) (cache.1.cacheQuery coordinate handle, cache.2 + 1) := by
  have absent : coordinate ∉ log := by
    intro present
    have populated :=  (prior.domain coordinate).mpr present
    simp only [missing, Option.isSome_none, Bool.false_eq_true] at populated
  have finite : (log ++ [coordinate]).toFinset = insert coordinate log.toFinset := by
    ext other
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
    exact or_comm
  constructor
  · intro other
    by_cases same : other = coordinate
    · subst other
      simp only [QueryCache.cacheQuery_self, Option.isSome_some, List.mem_append, List.mem_singleton,
        or_true, iff_self]
    · rw [QueryCache.cacheQuery_of_ne cache.1 handle same, prior.domain]
      simp only [List.mem_append, List.mem_singleton, same, or_false]
  · rw [finite, Finset.card_insert_of_notMem (by simpa only [List.mem_toFinset] using absent)]
    rw [prior.counter]
  · intro other value found
    by_cases same : other = coordinate
    · subst other
      rw [QueryCache.cacheQuery_self] at found
      cases Option.some.inj found
      rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_new coordinate log absent,
        ← prior.counter]
      exact chosen
    · rw [QueryCache.cacheQuery_of_ne cache.1 handle same] at found
      rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_stable other log [coordinate]
        ((prior.domain other).mp (by simp only [found, Option.isSome_some]))]
      exact prior.selected other value found

/-- The three source-derived cache transition cases preserve chronological constructor classification. -/
theorem rootMove_log (index : Nat) (log : List Message) (coordinate : Message)
    (before : RootCacheH) (result : Handle × RootCacheH) (prior : CacheLog index log before)
    (actual : RootMove index coordinate before result) : CacheLog index (log ++ [coordinate]) result.2 := by
  cases actual with
  | cached handle found =>
      exact cacheLog_repeat index log before prior coordinate
        ((prior.domain coordinate).mp (by simp only [found, Option.isSome_some]))
  | selected missing chosen =>
      exact cacheLog_insert index log before prior coordinate .root missing (by simp only [chosen])
  | uniform sampled missing unchosen =>
      exact cacheLog_insert index log before prior coordinate (.known (RawCtxFreshChainCut.concreteChain sampled))
        missing (by simp only [reduceCtorEq, unchosen])

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.CacheLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.CacheLog
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.CacheChronology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.CacheChronology
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cacheLog_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cacheLog_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cacheLog_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cacheLog_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cacheLog_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.cacheLog_insert

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.rootMove_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.rootMove_log
