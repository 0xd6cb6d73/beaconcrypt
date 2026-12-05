-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconPrepareFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotRoot

/-! Actual root memoization keeps every literal, absent and atom branch, the original root ordinal and full pre-call receipt. Its ordinary draws use the same original ambient computation and leave CTX unchanged; newly retained receipt cuts are derived from the actual incoming prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private def afterLeaf (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (reply : Option CellService.Handle)
    (rootCache : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) : State n source P KemSK :=
  let native := match reply with
    | none => before.1.1
    | some handle => {before.1.1 with
        roots := Function.update before.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle}
  let entry : WordRead n source P KemSK := ⟨(before.1.1, before.1.2.1), request, word, reply⟩
  let past := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.1.2.2 ++ [entry]
    else before.1.2.2
  ((native, (before.1.2.1, past)), rootCache)

private noncomputable def leafReply (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (rootCache : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :
    OracleComp ServiceSpec (Option CellService.Handle × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :=
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    match word with
    | .literal value =>
        let expanded := PqxdhSecretInputKdf.expandRoot hmac
          (PqxdhSecretInputKdf.extract hmac ((PqxdhRefinement.absBytes request.input).take 160 ++ value.toList))
        pure (some (.known (RawCtxFreshChainCut.concreteChain expanded)), rootCache)
    | .atom => (fun result => (some result.1, result.2)) <$> (root index
        (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request)).run rootCache
  else pure (none, rootCache)

private noncomputable def nativeLeafReply (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (rootCache : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :
    ProbComp (Option CellService.Handle × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :=
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    match word with
    | .literal value =>
        let expanded := PqxdhSecretInputKdf.expandRoot hmac
          (PqxdhSecretInputKdf.extract hmac ((PqxdhRefinement.absBytes request.input).take 160 ++ value.toList))
        pure (some (.known (RawCtxFreshChainCut.concreteChain expanded)), rootCache)
    | .atom => (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootH index
            (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request)).run rootCache)
  else pure (none, rootCache)

private theorem leaf_reply_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (rootCache : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH) :
    simulateQ (evaluateCells crypto world stop direction ordinal) (leafReply hmac index request word rootCache) =
      simulateQ Known.coin (nativeLeafReply crypto world stop hmac index request word rootCache) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value => simp only [leafReply, nativeLeafReply, admitted, ite_true, simulateQ_pure]
    | atom =>
        simp only [leafReply, nativeLeafReply, admitted, ite_true, simulateQ_map]
        rw [root_source crypto world stop direction ordinal index _ rootCache]
  · simp only [leafReply, nativeLeafReply, admitted, ite_false, simulateQ_pure]

private theorem leaf_run (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) (before : State n source P KemSK) :
    ((rootLeaf hmac index request word).run before) =
      (fun result => (result.1, afterLeaf request word before result.1 result.2)) <$>
        leafReply hmac index request word before.2 := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word <;> simp only [rootLeaf, leafReply, admitted, ite_true, StateT.run, bind_pure_comp] <;> rfl
  · simp only [rootLeaf, leafReply, admitted, ite_false, StateT.run, bind_pure_comp]
    rfl

/-- The actual root leaf uses the same original memoized root draw and leaves the entire CTX source state unchanged. -/
theorem leaf_component_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((rootLeaf hmac index request word).run before))).run ctx =
      (fun result => ((result.1, afterLeaf request word before result.1 result.2), ctx)) <$>
        nativeLeafReply crypto world stop hmac index request word before.2 := by
  rw [leaf_run]
  simp only [simulateQ_map, leaf_reply_source, StateT.run_map]
  rw [Component.coin_program_source]
  simp only [Functor.map_map]

private theorem after_leaf_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (reply : Option CellService.Handle)
    (rootCache : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.RootCacheH)
    (held : PrefixInv key ctx before) : PrefixInv key ctx (afterLeaf request word before reply rootCache) := by
  rcases held with ⟨domain, caches, heldLocal, untouched⟩
  cases reply <;> refine ⟨domain, ⟨caches.1, ?_⟩, heldLocal, untouched⟩
  all_goals
    intro entry member
    by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request
    · simp only [afterLeaf, fixed, ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with old | rfl
      · exact caches.2 entry old
      · exact caches.1
    · simp only [afterLeaf, fixed, ite_false] at member
      exact caches.2 entry member

/-- Every actual root result preserves complete current and historical prefix fields; a new receipt retains the genuine pre-call Native/provider snapshot at its own cut. -/
theorem leaf_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (Option CellService.Handle × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((rootLeaf hmac index request word).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [leaf_component_run, support_map] at supported
  obtain ⟨raw, _reached, rfl⟩ := supported
  exact after_leaf_prefix key ctx request word before raw.1 raw.2 held

/-- Complete original root replies, Native/provider/history/root-cache fields and unchanged CTX are recovered together, without an invariant or body-source premise. -/
theorem leaf_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((rootLeaf hmac index request word).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH hmac index request word).run
            (projectState key ctx.2.cache before)) := by
  have original := root_leaf_source crypto world stop direction ordinal key ctx.2.cache hmac index request word before
  have lifted := congrArg (fun work => (simulateQ (Component.source decode ctxCrypto key) work).run ctx) original
  simp only [simulateQ_map, StateT.run_map, Component.coin_program_source] at lifted
  rw [leaf_component_run] at lifted ⊢
  simpa only [Functor.map_map, Prod.map_def, id_eq] using lifted

private theorem program_run (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (rootProgram hmac index query).run before =
      (fun result => (result.1.isSome,
        (if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
          then before.1 ++ [result.1] else before.1, result.2))) <$>
            (rootLeaf hmac index (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2).run before.2 := by
  simp only [rootProgram, StateT.run, bind_pure_comp]

private theorem native_program_run (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH hmac index query).run before =
      (fun result => (result.1.isSome,
        (if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
          then before.1 ++ [result.1] else before.1, result.2))) <$>
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH hmac index
              (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2).run before.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH, StateT.run, bind_pure_comp]

/-- Actual Fixed-guarded optional observations and complete native Word plus unchanged CTX agree together for the original root query. -/
theorem program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((rootProgram hmac index query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH hmac index query).run
            (before.1, projectState key ctx.2.cache before.2)) := by
  have law := leaf_source decode ctxCrypto key crypto world stop direction ordinal hmac index
    (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2 before.2 ctx
  have mapped := congrArg (fun work => (fun result => ((result.1.1.isSome,
    (if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)
      then before.1 ++ [result.1.1] else before.1, result.1.2)), result.2)) <$> work) law
  simpa only [program_run, native_program_run, simulateQ_map, StateT.run_map, Functor.map_map] using mapped

/-- The actual observed root query preserves every complete prefix field at its same supported root result. -/
theorem program_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : (Bool × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((rootProgram hmac index query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  rw [program_run] at supported
  simp only [simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  exact leaf_prefix decode ctxCrypto key crypto world stop direction ordinal hmac index
    (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1) query.2 before.2 ctx held raw reached

/-- Root queries retain the entire CTX state and actual current ROM cut; no Native mask or hidden callback is assumed. -/
theorem program_frame
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (Bool × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((rootProgram hmac index query).run before))).run ctx)) :
    result.2 = ctx ∧ result.1.2.2.1.1.server.world.world.primitive.2 = before.2.1.1.server.world.world.primitive.2 := by
  rw [program_run] at supported
  simp only [simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  rw [leaf_component_run, support_map] at reached
  obtain ⟨leaf, _supported, rfl⟩ := reached
  refine ⟨rfl, ?_⟩
  rcases leaf with ⟨reply, rootCache⟩
  cases reply <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_component_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_component_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_component_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.root_leaf_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_component_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_component_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.leaf_component_run]
