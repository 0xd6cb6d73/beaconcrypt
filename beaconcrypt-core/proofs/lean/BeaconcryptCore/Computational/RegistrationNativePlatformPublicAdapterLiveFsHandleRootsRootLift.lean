-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsProjection
/-! The complete actual handle root leaf projects to the original instrumented byte compiler branch over the pinned-root interpreter. Replies, native state, frozen receipt trace, root cache and fresh count are all retained. -/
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

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- The actual admitted root reply and full cache/count project to the original pinned byte root interpreter. -/
theorem admitted_root_lift (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (request : agreement.RootKdfRequest) (word : Word) (before : RootCacheH)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request) :
    Prod.map (fun handle => replyBytes crypto value (some handle)) (projectRootCache crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((root hmac index (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index value)
        (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word)).run
          (projectRootCache crypto value before) := by
  cases word with
  | literal shared =>
      rw [known_reply hmac index (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request (.literal shared)) before (.known (RawCtxFreshChainCut.concreteChain
        (PqxdhSecretInputKdf.expandRoot hmac (PqxdhSecretInputKdf.extract hmac
          (((RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request (.literal shared)).head.toList) ++ shared.toList))))) rfl]
      simp only [simulateQ_pure, map_pure, Prod.map_def, replyBytes,
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize,
        RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_true, StateT.run_pure,
        RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key, List.Vector.toList_mk]
      rfl
  | atom =>
      have lifted := congrArg (fun work => Prod.map
        (fun output => core.option.Option.Some (PqxdhRootTableInitialization.rootArray output)) id <$> work)
        (root_lift crypto value index (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request) before)
      simpa only [Functor.map_map, Prod.map_def, id_eq, rootValue_bytes, root,
        RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message,
        RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message, List.Vector.toList_mk,
        RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_true,
        simulateQ_map, simulateQ_spec_query, StateT.run_map, replyBytes] using lifted

/-- The byte root leaf keeps its original native/provider state and records its actual optional reply. -/
noncomputable def bytePost (request : agreement.RootKdfRequest) (word : Word)
    (before : StateB n source P KemSK)
    (result : core.option.Option (Array U8 32#usize) × RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :
    core.option.Option (Array U8 32#usize) × StateB n source P KemSK :=
  (result.1, ((before.1.1, (before.1.2.1,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace (before.1.1, before.1.2.1)
      (.inr (request, word)) result.1 before.1.2.2)), result.2))

/-- This is the original root-valued leaf and trace operation over the promoted pinned-root interpreter. -/
noncomputable def byteLeaf (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (value : PqxdhSecretInputKdf.RootOutput) (request : agreement.RootKdfRequest) (word : Word) :
    StateT (StateB n source P KemSK) ProbComp (core.option.Option (Array U8 32#usize)) := fun before =>
  bytePost request word before <$>
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index value)
      (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word)).run before.2

/-- The complete actual handle root leaf projects to the original byte reply, state, trace, cache and fresh count. -/
theorem leaf_lift (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (prior : LiveKnownH hmac before.2.1 before.1.1) :
    Prod.map (replyBytes crypto value) (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((rootLeafH hmac index request word).run before) =
      (byteLeaf hmac index value request word).run (projW crypto value before) := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [leaf_admitted hmac index request word before admitted, simulateQ_map, Functor.map_map]
    change _ = bytePost request word (projW crypto value before) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index value)
        (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word)).run
          (projectRootCache crypto value before.2)
    rw [← admitted_root_lift hmac crypto value index request word before.2 admitted, Functor.map_map]
    apply PqxdhDeploymentEnvironmentReal.map_congr_support
    exact fun sampled supported => congrArg (fun state => (replyBytes crypto value (some sampled.1), state))
      (leaf_some_project hmac crypto value index request word before sampled prior
        (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported))
  · rw [leaf_refused hmac index request word before admitted, simulateQ_pure, map_pure]
    change pure _ = bytePost request word (projW crypto value before) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index value)
        (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word)).run
          (projectRootCache crypto value before.2)
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordExpand.root, admitted, ite_false,
      simulateQ_pure, StateT.run_pure, map_pure]
    exact congrArg (fun state => (pure (core.option.Option.None, state) :
      ProbComp (core.option.Option (Array U8 32#usize) × StateB n source P KemSK)))
      (leaf_none_project crypto value request word before)

/-- The compared byte leaf is exactly the actual instrumented root branch of the original Word compiler stack. -/
theorem byte_leaf_source {E : Type} (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (value : PqxdhSecretInputKdf.RootOutput) (request : agreement.RootKdfRequest) (word : Word)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
        (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp))
    (before : StateB n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument
        (RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation hmac ordinary))
      (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index value)
      (.inr (.inl (.inr (request, word))))).run before =
      (byteLeaf hmac index value request word).run before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument,
    RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation, StateT.run,
    simulateQ_map, map_apply, Functor.map_map, byteLeaf,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update]
  rfl

/-- The full projected handle leaf is the actual instrumented source compiler's root branch, with no source equation premise. -/
theorem leaf_lift_source {E : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
        (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp))
    (prior : LiveKnownH hmac before.2.1 before.1.1) :
    Prod.map (replyBytes crypto value) (projW crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((rootLeafH hmac index request word).run before) =
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument
          (RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation hmac ordinary))
        (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index value)
        (.inr (.inl (.inr (request, word))))).run (projW crypto value before) :=
  (leaf_lift hmac crypto value index request word before prior).trans
    (byte_leaf_source hmac index value request word ordinary (projW crypto value before)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.admitted_root_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.admitted_root_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.bytePost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.bytePost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteLeaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteLeaf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_leaf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byte_leaf_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_lift_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.root_lift, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.restore_root, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation]
