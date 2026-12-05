-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceStop
import BeaconcryptCore.Computational.RawCtxSelectedQueryTrace
/-! The handle root cache selects one fresh coordinate by its private ordinal. Other fresh coordinates use the original uniform sampler; repeated coordinates retain their exact opaque handle. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)

abbrev CellSpec := CellService.Spec + unifSpec
abbrev RootOracleH := Message →ₒ Handle
abbrev RootCacheH := RootOracleH.QueryCache × Nat

def coins : QueryImpl unifSpec (OracleComp CellSpec) :=
  fun query => CellSpec.query (.inr query)

noncomputable def rootH (index : Nat) (message : Message) :
    StateT RootCacheH (OracleComp CellSpec) Handle := StateT.mk fun before =>
  match before.1 message with
  | some handle => pure (handle, before)
  | none => if before.2 = index then
      pure (.root, (before.1.cacheQuery message .root, before.2 + 1))
    else do
      let root ← simulateQ coins ($ᵗ RootOutput)
      let handle := Handle.known (RawCtxFreshChainCut.concreteChain root)
      pure (handle, (before.1.cacheQuery message handle, before.2 + 1))

noncomputable def rootValue (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) (handle : Handle) : RootOutput :=
  RawCtxSelectedQueryTrace.rootVector (CellService.realize source (CellService.ofRoot source root) handle)

noncomputable def projectRootTable (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (cache : RootOracleH.QueryCache) : PqxdhCorrelatedExpand.RootOracle.QueryCache :=
  QueryCache.ofFn fun message => (cache message).map (rootValue source root)

noncomputable def projectRootCache (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (before : RootCacheH) : RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache :=
  (projectRootTable source root before.1, before.2)

theorem rootValue_known (source : FixedHkdfSha512NoSaltSource) (root value : RootOutput) :
    rootValue source root (.known (RawCtxFreshChainCut.concreteChain value)) = value :=
  RawCtxSelectedQueryTrace.rootVector_concrete value

theorem rootValue_root (source : FixedHkdfSha512NoSaltSource) (root : RootOutput) :
    rootValue source root .root = root :=
  RawCtxSelectedQueryTrace.rootVector_concrete root

theorem projectRootTable_update (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (cache : RootOracleH.QueryCache) (message : Message) (handle : Handle) :
    projectRootTable source root (cache.cacheQuery message handle) =
      (projectRootTable source root cache).cacheQuery message (rootValue source root handle) := by
  apply QueryCache.ext
  intro other
  by_cases same : other = message
  · subst other
    simp [projectRootTable]
  · simp [projectRootTable, QueryCache.cacheQuery_of_ne, same]

theorem coins_eval (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    {Value : Type} (work : ProbComp Value) :
    simulateQ (CellService.worldZero source root) (simulateQ coins work) = work := by
  have same : CellService.worldZero source root ∘ₛ coins = QueryImpl.id' unifSpec := by
    funext query
    rfl
  rw [← QueryImpl.simulateQ_compose, same, simulateQ_id']

theorem root_lift (source : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (index : Nat) (message : Message) (before : RootCacheH) :
    Prod.map (rootValue source root) (projectRootCache source root) <$>
      simulateQ (CellService.worldZero source root) ((rootH index message).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index root (.inr message)).run
        (projectRootCache source root before) := by
  rcases before with ⟨cache, count⟩
  have lookup : projectRootTable source root cache message = (cache message).map (rootValue source root) := rfl
  cases found : cache message with
  | some handle =>
      simp [rootH, RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl,
        projectRootCache, lookup, found]
  | none =>
      by_cases selected : count = index
      · simp [rootH, RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl,
          projectRootCache, lookup, found, selected, projectRootTable_update, rootValue_root]
      · simp [rootH, RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl,
          projectRootCache, lookup, found, selected, coins_eval,
          projectRootTable_update, rootValue_known]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.CellSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.CellSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootOracleH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootOracleH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootValue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootTable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootCache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootCache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootValue_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootValue_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootValue_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootValue_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootTable_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootTable_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins_eval

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.root_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.root_lift

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.root_lift includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins_eval,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projectRootTable_update]
