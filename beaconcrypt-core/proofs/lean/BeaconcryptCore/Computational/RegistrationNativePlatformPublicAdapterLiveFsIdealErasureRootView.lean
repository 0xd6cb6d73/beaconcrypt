-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureDriverKernel

/-! Actual driver root interception keeps the original memoizer, literal/atom/refusal cases and Fixed-guarded pre-call receipt/observation. Each saved receipt uses its own entering physical table. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface PqxdhKemIndCca
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The actual root leaf on the complete entering kept state, retaining its one original memoizer and exact receipt. -/
noncomputable def erasedFinishRootLeaf (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) :
    StateT (SlotViewType n source P KemSK) (OracleComp ServiceSpec) (Option CellService.Handle) := fun before => do
  let result : Option CellService.Handle × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH ←
    if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
      match word with
      | .literal value =>
          let expanded := PqxdhSecretInputKdf.expandRoot hmac
            (PqxdhSecretInputKdf.extract hmac ((PqxdhRefinement.absBytes request.input).take 160 ++ value.toList))
          pure (some (.known (RawCtxFreshChainCut.concreteChain expanded)), before.2)
      | .atom => (fun result => (some result.1, result.2)) <$> (root index
          (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request)).run before.2
    else pure (none, before.2)
  let native : NativeViewType n source P := match result.1 with
    | none => before.1.1
    | some handle => (before.1.1.1, before.1.1.2.1, before.1.1.2.2.1,
        Function.update before.1.1.2.2.2.1 (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle,
        before.1.1.2.2.2.2)
  let entry : WordReadViewType n source P KemSK := (before.1.1, before.1.2.1, request, word, result.1)
  let past := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.1.2.2 ++ [entry]
    else before.1.2.2
  pure (result.1, ((native, before.1.2.1, past), result.2))

/-- All actual literal/atom/refusal/root-cache branches preserve their one reply and full reached view. -/
theorem finish_root_leaf_view (direction : Direction) (position : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) :
    Prod.map id (slotView direction position) <$> (rootLeaf hmac index request word).run before =
      (erasedFinishRootLeaf (source := source) hmac index request word).run (slotView direction position before) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value =>
      simp only [rootLeaf, erasedFinishRootLeaf, admitted, ite_true, StateT.run, pure_bind, map_pure]
      split_ifs <;> first | rfl | (simp only [finish_prod_map_eta, id_eq, slotView, wordView, List.map_append, List.map_cons, List.map_nil]; rfl)
    | atom =>
      simp only [rootLeaf, erasedFinishRootLeaf, admitted, ite_true, StateT.run, map_bind]
      apply bind_congr_of_forall_mem_support
      intro actual supported
      simp only [map_pure]
      cases actual.1 <;> split_ifs <;> first | rfl | (simp only [finish_prod_map_eta, id_eq, slotView, wordView, List.map_append, List.map_cons, List.map_nil]; rfl)
  · simp only [rootLeaf, erasedFinishRootLeaf, admitted, ite_false, StateT.run, pure_bind, map_pure]
    split_ifs <;> first | rfl | (simp only [finish_prod_map_eta, id_eq, slotView, wordView, List.map_append, List.map_cons, List.map_nil]; rfl)

/-- The original Fixed-guarded root observation list is retained beside the complete reached kept Word. -/
noncomputable def erasedFinishRootProgram (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    StateT (ObservedViewType n source P KemSK) (OracleComp ServiceSpec) Bool := fun before => do
  let request := RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1
  let result ← (erasedFinishRootLeaf (source := source) hmac index request selected.2).run before.2
  let observed := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.1 ++ [result.1]
    else before.1
  pure (result.1.isSome, (observed, result.2))

/-- The actual intercepted root program keeps the same original full-state pre-call receipt and reached observation. -/
theorem finish_root_program_view (direction : Direction) (position : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    Prod.map id (fun after => (after.1, slotView direction position after.2)) <$>
      (rootProgram hmac index selected).run before =
    (erasedFinishRootProgram (source := source) hmac index selected).run (before.1, slotView direction position before.2) := by
  let request := RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1
  let post := fun result : Option CellService.Handle × SlotViewType n source P KemSK =>
    (result.1.isSome,
      ((if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.1 ++ [result.1] else before.1), result.2))
  have lifted := congrArg (fun work => post <$> work)
    (finish_root_leaf_view direction position hmac index request selected.2 before.2)
  simpa only [rootProgram, erasedFinishRootProgram, StateT.run, bind_pure_comp, Functor.map_map,
    finish_prod_map_eta, Function.comp_def, id_eq, request, post] using lifted

/-- The actual root leaf changes only its root/receipt/cache coordinates and retains the same physical owner table. -/
theorem finish_root_leaf_table (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    result.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word <;>
      simp only [rootLeaf, admitted, ite_true, StateT.run, bind_pure_comp] at supported
    all_goals
      obtain ⟨actual, _, equal⟩ := mem_support_map_peel _ _ supported
      cases equal
      cases actual.1 <;> rfl
  · simp only [rootLeaf, admitted, ite_false, StateT.run, bind_pure_comp] at supported
    obtain ⟨actual, _, equal⟩ := mem_support_map_peel _ _ supported
    cases equal
    cases actual.1 <;> rfl

/-- Root observation bookkeeping keeps the same supported leaf's physical owner table. -/
theorem finish_root_program_table (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((rootProgram hmac index selected).run before)) :
    result.2.2.1.1.server.world.world.owners = before.2.1.1.server.world.world.owners := by
  simp only [rootProgram, StateT.run, bind_pure_comp] at supported
  obtain ⟨actual, reached, equal⟩ := mem_support_map_peel _ _ supported
  cases equal
  exact finish_root_leaf_table hmac index
    (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) selected.2 before.2 actual reached

/-- Detached owner classification uses that same reached physical table and needs no external frame. -/
theorem finish_root_program_owner_views (direction : Direction) (position : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((rootProgram hmac index selected).run before)) :
    projectedOwners direction position result.2.2.1.1 owners = projectedOwners direction position before.2.1.1 owners := by
  have table := finish_root_program_table hmac index selected before result supported
  unfold projectedOwners
  apply congrArg (fun f => owners.map f)
  funext current
  unfold beaconOwnerView eraseCompletedFor
  rw [table]

/-- Actual root interception lifted through the retained detached local layers. -/
noncomputable def erasedFinishBeaconRoot (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain) :
    FinishViewM n source P KemSK Bool := fun owners environment before =>
  (fun result => (((result.1, owners), environment), result.2)) <$>
    (erasedFinishRootProgram (source := source) hmac index query).run before

/-- The complete original Beacon root callback retains one joint reply and full reached local/Word view. -/
theorem finish_beacon_root_view (direction : Direction) (position : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    projectFinishLocals direction position <$>
      ((((beaconRoot hmac index query).run owners).run environment).run before) =
    ((((erasedFinishBeaconRoot hmac index query).run
      (projectedOwners direction position before.2.1.1 owners)).run environment).run
      (before.1, slotView direction position before.2)) := by
  let post := fun result : Bool × ObservedViewType n source P KemSK =>
    (((result.1, projectedOwners direction position before.2.1.1 owners), environment), result.2)
  have lifted := congrArg (fun work => post <$> work)
    (finish_root_program_view direction position hmac index query before)
  calc
    _ = post <$> (Prod.map id (fun after => (after.1, slotView direction position after.2)) <$>
        (rootProgram hmac index query).run before) := by
      simp only [beaconRoot, beaconBase, StateT.run, Functor.map_map]
      rw [← bind_pure_comp, ← bind_pure_comp]
      apply bind_congr_of_forall_mem_support
      intro actual supported
      simp only [projectFinishLocals, post, finish_prod_map_eta, id_eq]
      rw [finish_root_program_owner_views direction position hmac index query owners before actual supported]
    _ = _ := lifted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRootLeaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRootLeaf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_leaf_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_leaf_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRootProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRootProgram
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_leaf_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_leaf_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_table
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_owner_views' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_owner_views
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishBeaconRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishBeaconRoot
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_root_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_root_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFinishRootLeaf includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_leaf_view]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_beacon_root_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_root_program_owner_views]
