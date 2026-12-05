-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRootLift
/-! The mathematical source root map follows exact actual leaf replies, including refusal and repeated coordinates. Source resumption reconstructs each Server or Beacon completion from the reached map without byte matching. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The mathematical source map interprets every current opaque reference at its own symbolic coordinate. -/
noncomputable def sourceRoots (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P) :
    RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots :=
  fun key => (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value) (before.roots key)).bytes

/-- Updating one opaque coordinate commutes with its mathematical source-map update without injectivity. -/
theorem sourceRoots_update (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : NativeH n source P) (key : Key) (handle : Handle) :
    sourceRoots crypto value {before with roots := Function.update before.roots key handle} =
      Function.update (sourceRoots crypto value before) key
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value) handle).bytes := by
  funext other
  by_cases same : other = key
  · subst other
    simp only [sourceRoots, Function.update_self]
  · simp only [sourceRoots, Function.update_of_ne same]

/-- Every deterministic leaf update records precisely its interpreted optional reply in the original source map. -/
theorem leaf_roots_track (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (request : agreement.RootKdfRequest) (word : Word)
    (before : StateH n source P KemSK) (result : Option Handle × RootCacheH) :
    sourceRoots crypto value (leafResult request word before result).2.1.1 =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track (.root request, word)
        (replyBytes crypto value result.1) (sourceRoots crypto value before.1.1) := by
  rcases result with ⟨optional, cache⟩
  cases optional with
  | none => rfl
  | some handle =>
      exact sourceRoots_update crypto value before.1.1
        (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle

/-- The actual root leaf retains the exact source-map record on every supported reply and reached state. -/
theorem root_leaf_track (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    sourceRoots crypto value result.2.1.1 =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track (.root request, word)
        (replyBytes crypto value result.1) (sourceRoots crypto value before.1.1) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, support_map] at supported
    obtain ⟨actual, first, rfl⟩ := supported
    exact leaf_roots_track crypto value request word before (some actual.1, actual.2)
  · rw [leaf_refused hmac index request word before admitted, mem_support_pure_iff] at supported
    subst result
    exact leaf_roots_track crypto value request word before (none, before.2)

/-- Full actual leaf projection also retains the reached source root map used by subsequent completion and token restoration. -/
theorem leaf_lift_tracked (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (prior : LiveKnownH hmac before.2.1 before.1.1) :
    (fun result => (replyBytes crypto value result.1,
      (sourceRoots crypto value result.2.1.1, projW crypto value result.2))) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((rootLeafH hmac index request word).run before) =
      (fun result => (result.1,
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track (.root request, word)
          result.1 (sourceRoots crypto value before.1.1), result.2))) <$>
        (byteLeaf hmac index value request word).run (projW crypto value before) := by
  rw [← leaf_lift hmac crypto value index request word before prior, Functor.map_map]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual supported
  have reached := root_leaf_track hmac crypto value index request word before actual
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
  simp only [Prod.map_def, reached]

/-- Each actual optional root reply resumes to the literal original Server, Beacon or rejected effect using its reached source map. -/
theorem root_leaf_resume_source (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (pending : agreement.RootKdfPending) (word : Word) (before : StateH n source P KemSK)
    (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending) word).run before)) :
    pending.resume (replyBytes crypto value result.1) =
      .ok (RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret
        (sourceRoots crypto value result.2.1.1)
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word result.1.isSome)) := by
  rw [root_leaf_track hmac crypto value index _ word before result supported]
  cases reply : result.1 with
  | none =>
      exact RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none pending word
        (sourceRoots crypto value before.1.1)
  | some handle =>
      exact RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some pending word
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value) handle).bytes
        (sourceRoots crypto value before.1.1)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceRoots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceRoots_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.sourceRoots_update
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_roots_track' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_roots_track
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_leaf_track' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_leaf_track

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift_tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift_tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_leaf_resume_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_leaf_resume_source
