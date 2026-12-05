-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceLeafChronology
/-! A private source tag classifies a root handle by its constructor and stable fresh-query ordinal. The relation is independent of any sampled world and follows from the actual coherent reference cache. -/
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

/-- Only an atom at the selected fresh ordinal may carry the selected root constructor. -/
def Origin (index : Nat) (log : List Message) (root : Handle × Option Message) : Prop :=
  rootReferenceKind root.1 ∧ match root.2 with
  | none => ∃ chain, root.1 = .known chain
  | some coordinate => coordinate ∈ log ∧ (root.1 = .root ↔ freshOrdinal coordinate log = index)

theorem origin_append (index : Nat) (past future : List Message) (root : Handle × Option Message)
    (prior : Origin index past root) : Origin index (past ++ future) root := by
  rcases root with ⟨handle, tag⟩
  rcases prior with ⟨kind, classified⟩
  refine ⟨kind, ?_⟩
  cases tag with
  | none => exact classified
  | some coordinate =>
      exact ⟨List.mem_append_left _ classified.1, by
        rw [RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh.fresh_stable coordinate past future classified.1]
        exact classified.2⟩

/-- Coherence plus the same cache/log invariant classifies every live or recorded root reference. -/
theorem known_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) (log : List Message)
    (cache : RootCacheH) (chronology : CacheLog index log cache)
    (kinds : ∀ coordinate handle, cache.1 coordinate = some handle → rootReferenceKind handle)
    (key : Key) (handle : Handle) (known : KnownH hmac cache.1 key handle) :
    Origin index log (handle, keyTag key) := by
  refine ⟨KnownH_kind hmac cache.1 kinds key handle known, ?_⟩
  cases word : key.word with
  | literal value =>
      simp only [keyTag, word]
      exact ⟨_, by simpa only [KnownH, word] using known⟩
  | atom =>
      simp only [keyTag, word]
      have found : cache.1 (RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key) = some handle := by
        simpa only [KnownH, word] using known
      change RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message key ∈ log ∧ _
      exact ⟨(chronology.domain _).mp (by simp only [found, Option.isSome_some]), chronology.selected _ handle found⟩

/-- Every successful private receipt has its actual handle constructor classified by its source coordinate. -/
theorem receipt_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (state : StateH n source P KemSK) (prior : InvW hmac state) (chronology : CacheChronology index state)
    (entry : WordReadH n source P KemSK) (recorded : entry ∈ state.1.2.2)
    (handle : Handle) (reply : entry.reply = some handle) :
    Origin index (labelsH state.1.2.2) (handle, coordinateH entry) := by
  have coherent := prior.replies entry recorded handle reply
  rw [coordinate_key entry coherent.1]
  exact known_origin hmac index (labelsH state.1.2.2) state.2 chronology prior.cacheKinds _ handle coherent.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.Origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.Origin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.origin_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.origin_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.known_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.known_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receipt_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.receipt_origin
