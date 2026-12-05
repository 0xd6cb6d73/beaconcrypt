-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkEffects

/-! All-state structural query accounting and the actual root cache. Selected, cached and literal roots keep their real zero-query branches; every other miss retains its original32-byte sampler and full journal state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
variable {ι κ State Value : Type} {spec : OracleSpec ι} {targetSpec : OracleSpec κ}

/-- Structural full-state simulation multiplies a source allowance by an all-query/all-state step allowance. -/
theorem state_program_cost (impl : QueryImpl spec (StateT State (OracleComp targetSpec)))
    (work : OracleComp spec Value) (count stepCost : Nat)
    (bounded : work.IsTotalQueryBound count)
    (step : ∀ query before, ((impl query).run before).IsTotalQueryBound stepCost)
    (before : State) : ((simulateQ impl work).run before).IsTotalQueryBound (count * stepCost) := by
  apply IsQueryBound.simulateQ_run_of_step
    (combine := Nat.add) (mapBudget := fun b => b * stepCost) (stepBudget := fun _ _ => stepCost)
    bounded ?_ ?_ ?_ before
  · intro γ δ firstWork next first second hfirst hnext
    exact isTotalQueryBound_bind hfirst hnext
  · intro query budget state allowed
    exact step query state
  · intro query budget allowed
    change stepCost + (budget - 1) * stepCost = budget * stepCost
    have reduced : 1 + (budget - 1) = budget := by omega
    simpa only [Nat.add_mul, Nat.one_mul] using congrArg (fun amount => amount * stepCost) reduced

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The root cache preserves every actual handle and uses at most32 coins on any nonselected miss. -/
theorem root_cache_cost (index : Nat) (message : PqxdhCorrelatedExtractFamily.Message)
    (before : RootCacheH) : ((rootH index message).run before).IsTotalQueryBound 32 := by
  cases found : before.1 message with
  | some handle =>
    simp only [rootH, StateT.run, StateT.mk, found]
    trivial
  | none =>
    by_cases selected : before.2 = index
    · simp only [rootH, StateT.run, StateT.mk, found, selected, ↓reduceIte]
      trivial
    · simpa only [rootH, StateT.run, StateT.mk, found, selected, ↓reduceIte, bind_pure_comp,
        IsTotalQueryBound, isQueryBound_map_iff] using
        coins_cost ($ᵗ PqxdhSecretInputKdf.RootOutput) 32
          (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)

/-- Every literal or atom root leaf retains its complete native/provider/history/cache poststate. -/
theorem root_leaf_cost (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : WordStateH n source P KemSK × RootCacheH) :
    ((rootLeafH hmac index request word).run before).IsTotalQueryBound 32 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value =>
      simp only [rootLeafH, StateT.run, admitted, ↓reduceIte]
      trivial
    | atom =>
      simpa only [rootLeafH, StateT.run, admitted, ↓reduceIte, bind_map_left, bind_pure_comp,
        Functor.map_map, IsTotalQueryBound, isQueryBound_map_iff] using
        root_cache_cost index (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request) before.2
  · simp only [rootLeafH, StateT.run, admitted, ↓reduceIte]
    trivial

/-- The exact original observed root program retains its actual Bool reply and ordered observation list. -/
theorem root_program_cost (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × (WordStateH n source P KemSK × RootCacheH)) :
    ((rootProgramH hmac index query).run before).IsTotalQueryBound 32 := by
  simpa only [rootProgramH, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    root_leaf_cost hmac index (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
      query.2 before.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_cache_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_cache_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_leaf_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_leaf_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_program_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost includes [
  OracleComp.IsQueryBound.simulateQ_run_of_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_cache_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coins_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_program_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_leaf_cost]
