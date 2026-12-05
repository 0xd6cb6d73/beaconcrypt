-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsKinds
/-! The actual root leaf factors into a symbolic key query and its unchanged native-map, provider and Fixed-guarded receipt updates. Refused requests retain their original none result and observation behavior. -/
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

/-- The original leaf updates only its referenced key and appends the original pre-call snapshot under Fixed. -/
noncomputable def leafResult (request : agreement.RootKdfRequest) (word : Word)
    (before : StateH n source P KemSK) (result : Option Handle × RootCacheH) :
    Option Handle × StateH n source P KemSK :=
  let native := match result.1 with
    | none => before.1.1
    | some handle => { before.1.1 with roots := Function.update before.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle }
  let entry : WordReadH n source P KemSK := ⟨(before.1.1, before.1.2.1), request, word, result.1⟩
  let past := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then
      before.1.2.2 ++ [entry] else before.1.2.2
  (result.1, ((native, (before.1.2.1, past)), result.2))

/-- An admitted actual leaf uses the same symbolic-key root service before the original state update. -/
theorem leaf_admitted (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request) :
    (rootLeafH hmac index request word).run before =
      (fun result => leafResult request word before (some result.1, result.2)) <$>
        ((root hmac index (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)).run before.2) := by
  cases word with
  | literal value =>
      rw [known_reply hmac index (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request (.literal value)) before.2
        (.known (RawCtxFreshChainCut.concreteChain (PqxdhSecretInputKdf.expandRoot hmac
          (PqxdhSecretInputKdf.extract hmac ((PqxdhRefinement.absBytes request.input).take 160 ++ value.toList))))) rfl]
      simp only [rootLeafH, StateT.run, admitted, ite_true, pure_bind, map_pure, leafResult]
  | atom =>
      simp only [rootLeafH, root, RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.message,
        RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message, leafResult, admitted,
        ite_true, StateT.run, List.Vector.toList_mk, Functor.map_map, bind_pure_comp]


/-- A refused request keeps the original none result and still follows the original Fixed observation guard. -/
theorem leaf_refused (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (refused : ¬ RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request) :
    (rootLeafH hmac index request word).run before = pure (leafResult request word before (none, before.2)) := by
  simp only [rootLeafH, StateT.run, refused, ite_false, pure_bind, leafResult]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leafResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leafResult
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.known_reply]
