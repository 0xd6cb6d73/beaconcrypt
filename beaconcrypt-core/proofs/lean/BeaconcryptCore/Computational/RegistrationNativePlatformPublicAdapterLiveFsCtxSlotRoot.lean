-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotService
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotProvider
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordRootLeaf

/-! Root memoization keeps the original ordinal and complete handle table. Literal inputs stay literal, atom inputs use the same one selected reference and ordinary root draws, and every Fixed-guarded receipt retains its exact original pre-call Native/provider snapshot without an extra mask. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open PqxdhSecretInputKdf (RootOutput)
open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The literal source root memoizer selects by private ordinal and preserves repeated handles exactly. -/
noncomputable def root (index : Nat) (message : Message) :
    StateT RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH (OracleComp ServiceSpec) Handle := fun before =>
  match before.1 message with
  | some handle => pure (handle, before)
  | none => if before.2 = index then
      pure (.root, (before.1.cacheQuery message .root, before.2 + 1))
    else do
      let sampled ← simulateQ ctxQueries (simulateQ Known.coin ($ᵗ RootOutput))
      let handle := Handle.known (RawCtxFreshChainCut.concreteChain sampled)
      pure (handle, (before.1.cacheQuery message handle, before.2 + 1))

/-- Every root table hit/selected ordinal/ordinary fresh draw has the exact original complete source result. -/
theorem root_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal index : Nat) (message : Message)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :
    simulateQ (evaluateCells crypto world stop direction ordinal) ((root index message).run before) =
      simulateQ Known.coin (simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH index message).run before)) := by
  rcases before with ⟨cache, count⟩
  cases found : cache message with
  | some handle =>
      simp only [root, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH, StateT.run, StateT.mk, found, simulateQ_pure]
  | none =>
      by_cases selected : count = index
      · simp only [root, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH, StateT.run, StateT.mk, found,
          selected, ite_true, simulateQ_pure]
      · simp only [root, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH, StateT.run, StateT.mk, found,
          selected, ite_false, simulateQ_bind, simulateQ_pure, evaluate_ctx, original_coins_source]

/-- The actual root leaf retains literal/absent/atom cases and its complete pre-call snapshot under the original Fixed guard. -/
noncomputable def rootLeaf {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) :
    ServiceM n source P KemSK (Option Handle) := fun before => do
  let result : Option Handle × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH ←
    if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
      match word with
      | .literal value =>
          let expanded := PqxdhSecretInputKdf.expandRoot hmac
            (PqxdhSecretInputKdf.extract hmac ((PqxdhRefinement.absBytes request.input).take 160 ++ value.toList))
          pure (some (.known (RawCtxFreshChainCut.concreteChain expanded)), before.2)
      | .atom => (fun result => (some result.1, result.2)) <$> (root index
          (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request)).run before.2
    else pure (none, before.2)
  let native := match result.1 with
    | none => before.1.1
    | some handle =>
        {before.1.1 with
          roots := Function.update before.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle}
  let entry : WordRead n source P KemSK := ⟨(before.1.1, before.1.2.1), request, word, result.1⟩
  let past := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then
      before.1.2.2 ++ [entry]
    else before.1.2.2
  pure (result.1, ((native, (before.1.2.1, past)), result.2))

/-- Actual per-call observations append exactly the original Fixed-guarded optional handle in order. -/
noncomputable def rootProgram {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (List (Option Handle) × State n source P KemSK) (OracleComp ServiceSpec)) := fun selected before => do
  let request := RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1
  let result ← (rootLeaf hmac index request selected.2).run before.2
  let observed := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then
      before.1 ++ [result.1]
    else before.1
  pure (result.1.isSome, (observed, result.2))

/-- Every literal, absent and atom root leaf preserves the complete original Native/provider/receipt/root-cache result. -/
theorem root_leaf_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) (before : State n source P KemSK) :
    Prod.map id (projectState key cache) <$>
      simulateQ (evaluateCells crypto world stop direction ordinal) ((rootLeaf hmac index request word).run before) =
    simulateQ Known.coin (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH hmac index request word).run
        (projectState key cache before))) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value =>
        simp only [rootLeaf, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH, admitted,
          ite_true, StateT.run, pure_bind, simulateQ_pure, map_pure, Prod.map_def, id_eq, projectState, projectWord]
        split_ifs <;> simp only [projectNative, projectRead, List.map_append, List.map_cons, List.map_nil]
    | atom =>
        simp only [rootLeaf, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH, admitted,
          ite_true, StateT.run, simulateQ_bind, simulateQ_pure, map_bind, map_pure,
          Prod.map_def, id_eq, projectState, projectWord, bind_map_left]
        have memo := root_source crypto world stop direction ordinal index
          (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request) before.2
        dsimp only [StateT.run] at memo
        rw [memo]
        apply bind_congr
        intro result
        split_ifs <;> simp only [projectNative, projectRead, List.map_append, List.map_cons, List.map_nil]
  · simp only [rootLeaf, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH, admitted,
      ite_false, StateT.run, pure_bind, simulateQ_pure, map_pure, Prod.map_def, id_eq, projectState, projectWord]
    split_ifs <;> simp only [projectRead, List.map_append, List.map_cons, List.map_nil]

/-- Actual Fixed-guarded observation order and the entire persistent root-leaf source state agree together. -/
theorem root_program_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (key : CtxKey) (cache : CtxRO.QueryCache) (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × State n source P KemSK) :
    Prod.map id (Prod.map id (projectState key cache)) <$>
      simulateQ (evaluateCells crypto world stop direction ordinal) ((rootProgram hmac index query).run before) =
    simulateQ Known.coin (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH hmac index query).run
        (before.1, projectState key cache before.2))) := by
  simp only [rootProgram, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH,
    StateT.run, bind_pure_comp, simulateQ_map, Functor.map_map, Prod.map_def, id_eq]
  have leaf := root_leaf_source crypto world stop direction ordinal key cache hmac index
    (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2 before.2
  dsimp only [StateT.run] at leaf
  rw [← leaf]
  simp only [Functor.map_map, Prod.map_def, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootLeaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootLeaf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_leaf_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_leaf_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_leaf_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootLeaf excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectNative,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH]
