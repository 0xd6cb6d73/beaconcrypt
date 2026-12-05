-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient
/-! The live root leaf keeps literal roots concrete, memoizes atom roots as opaque handles, and records the exact original pre-call snapshots and Fixed-guarded observations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
/-! The leaf stores each successful reference and retains persistent and per-call observations under the original Fixed guard. -/
section RootLeaf
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

noncomputable def rootLeafH (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word) :
    StateT (WordStateH n source P KemSK × RootCacheH) (OracleComp (CellService.Spec + unifSpec))
      (Option Handle) := fun before => do
  let result : Option Handle × RootCacheH ←
    if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
      match word with
      | .literal value =>
          let root := PqxdhSecretInputKdf.expandRoot hmac
            (PqxdhSecretInputKdf.extract hmac
              ((PqxdhRefinement.absBytes request.input).take 160 ++ value.toList))
          pure (some (.known (RawCtxFreshChainCut.concreteChain root)), before.2)
      | .atom => (fun result => (some result.1, result.2)) <$>
          (rootH index (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request)).run before.2
    else pure (none, before.2)
  let native := match result.1 with
    | none => before.1.1
    | some handle => { before.1.1 with roots := Function.update before.1.1.roots (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word) handle }
  let entry : WordReadH n source P KemSK :=
    ⟨(before.1.1, before.1.2.1), request, word, result.1⟩
  let past := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then
      before.1.2.2 ++ [entry]
    else before.1.2.2
  pure (result.1, ((native, (before.1.2.1, past)), result.2))

noncomputable def rootProgramH (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec
      (StateT (List (Option Handle) × (WordStateH n source P KemSK × RootCacheH))
        (OracleComp (CellService.Spec + unifSpec))) := fun selected before => do
  let request := RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1
  let result ← (rootLeafH hmac index request selected.2).run before.2
  let observed := if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then
      before.1 ++ [result.1]
    else before.1
  pure (result.1.isSome, (observed, result.2))
end RootLeaf

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootLeafH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.rootProgramH
