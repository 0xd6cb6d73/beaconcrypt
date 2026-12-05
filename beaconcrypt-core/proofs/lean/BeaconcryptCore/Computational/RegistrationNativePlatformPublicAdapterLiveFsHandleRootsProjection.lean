-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRetained
/-! Mathematical root-leaf projection preserves the full native restoration and the original byte trace. Earlier receipts keep their frozen pre-call maps; optional replies reconstruct exact source bytes for every root constructor. -/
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

/-- A root query preserves the entire restored native state of all previously live references. -/
theorem render_native_root (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (key : Key) (cache : RootCacheH) (result : Handle × RootCacheH)
    (native : NativeH n source P) (prior : LiveKnownH hmac cache.1 native)
    (supported : result ∈ support ((root hmac index key).run cache)) :
    renderNative crypto value { native with roots := Function.update native.roots key result.1 } = renderNative crypto value native := by
  have restored := restore_root hmac index
    (fun handle => (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value) handle).bytes)
    (renderEnvironment crypto value) native.roots key cache result native.server
    ((live_stored hmac cache.1 native).mp prior) supported
  exact congrArg (fun frontend : RegistrationServerFrontendCompiler.State n =>
    ((⟨frontend, native.beacons, native.parsedAccepts⟩, native.platform) :
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native (n := n) (source := source) (P := P))) restored

/-- Root-vector projection reconstructs the exact interpreted native bytes for every cached constructor. -/
theorem rootValue_bytes (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (handle : Handle) :
    PqxdhRootTableInitialization.rootArray (rootValue crypto value handle) =
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value) handle).bytes :=
  RegistrationBoundSource.root_value_array _

/-- Optional handle replies are interpreted only in the mathematical source projection. -/
noncomputable def replyBytes (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) : Option Handle → core.option.Option (Array U8 32#usize)
  | none => .None
  | some handle => .Some (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value) handle).bytes

/-- The byte leaf retains its native/provider state and performs the original Fixed-guarded root-trace update. -/
noncomputable def byteLeafResult (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (request : agreement.RootKdfRequest) (word : Word)
    (before : StateH n source P KemSK) (result : Option Handle × RootCacheH) : StateB n source P KemSK :=
  let projected := renderWord crypto value before.1
  ((projected.1, (projected.2.1,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace (projected.1, projected.2.1)
      (.inr (request, word)) (replyBytes crypto value result.1) projected.2.2)),
    projectRootCache crypto value result.2)

/-- An actual successful handle leaf projects to the original byte trace with the unchanged restored native state. -/
theorem leaf_some_project (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (request : agreement.RootKdfRequest) (word : Word) (before : StateH n source P KemSK)
    (result : Handle × RootCacheH) (prior : LiveKnownH hmac before.2.1 before.1.1)
    (supported : result ∈ support ((root hmac index (RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key request word)).run before.2)) :
    projW crypto value (leafResult request word before (some result.1, result.2)).2 =
      byteLeafResult crypto value request word before (some result.1, result.2) := by
  have native := render_native_root hmac crypto value index _ before.2 result before.1.1 prior supported
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;>
    simp only [projW, leafResult, byteLeafResult, renderWord, renderRead,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, replyBytes, native,
      fixed, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil]

/-- A none leaf projects the same conditional receipt and unchanged native/provider/cache state. -/
theorem leaf_none_project (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (request : agreement.RootKdfRequest)
    (word : Word) (before : StateH n source P KemSK) :
    projW crypto value (leafResult request word before (none, before.2)).2 =
      byteLeafResult crypto value request word before (none, before.2) := by
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request <;>
    simp only [projW, leafResult, byteLeafResult, renderWord, renderRead,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, replyBytes,
      fixed, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.render_native_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.render_native_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootValue_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.rootValue_bytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.replyBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.replyBytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteLeafResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteLeafResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_some_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_some_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_none_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_none_project

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_some_project includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.restore_root, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderRead]
