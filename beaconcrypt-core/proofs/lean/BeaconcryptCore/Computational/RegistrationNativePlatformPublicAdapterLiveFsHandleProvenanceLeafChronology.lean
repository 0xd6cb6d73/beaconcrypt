-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceCacheLog
/-! Completed actual root leaves synchronize pinned-cache transitions with their permanent source receipts. Literals and refused requests preserve the coordinate log; admitted atoms append their exact coordinate. -/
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

open RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily (Admitted message)

theorem leafResult_labels_admitted (request : agreement.RootKdfRequest) (word : Word)
    (before : StateH n source P KemSK) (result : Option Handle × RootCacheH) (admitted : Admitted request) :
    labelsH (leafResult request word before result).2.1.2.2 = labelsH before.1.2.2 ++
      (match word with | .literal _ => [] | .atom => [message request]) := by
  cases word <;> simp [leafResult,
    show RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request from admitted.2,
    labelsH, coordinateH, admitted]

theorem leafResult_labels_refused (request : agreement.RootKdfRequest) (word : Word)
    (before : StateH n source P KemSK) (result : Option Handle × RootCacheH) (refused : ¬ Admitted request) :
    labelsH (leafResult request word before result).2.1.2.2 = labelsH before.1.2.2 := by
  cases word <;> by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;>
    simp [leafResult, fixed, labelsH, coordinateH, refused]

/-- Every actual completed root leaf preserves the pinned source-log classification. -/
theorem leaf_chronology (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK) (prior : CacheChronology index before)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    CacheChronology index result.2 := by
  by_cases admitted : Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨rooted, actual, rfl⟩ := supported
    change CacheLog index (labelsH (leafResult request word before (some rooted.1, rooted.2)).2.1.2.2) rooted.2
    rw [leafResult_labels_admitted request word before (some rooted.1, rooted.2) admitted]
    cases word with
    | literal value =>
        simp only [root, RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key,
          StateT.run_pure, mem_support_pure_iff] at actual
        cases actual
        simpa only [CacheChronology, List.append_nil] using prior
    | atom =>
        change rooted ∈ support ((rootH index (message request)).run before.2) at actual
        exact rootMove_log index (labelsH before.1.2.2) (message request) before.2 rooted prior
          (rootH_move index (message request) before.2 rooted actual)
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    cases supported
    change CacheLog index (labelsH (leafResult request word before (none, before.2)).2.1.2.2) before.2
    rw [leafResult_labels_refused request word before (none, before.2) admitted]
    exact prior

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leafResult_labels_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leafResult_labels_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leafResult_labels_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leafResult_labels_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_chronology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.leaf_chronology
