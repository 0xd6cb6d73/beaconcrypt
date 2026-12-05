-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep
/-! A single actual low callback preserves both symbolic witness and private memo invariants. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoLow
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep (State Related step testedDepth)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState (Referenced)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore (reference)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (roster)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK World : Type}

/-- The actual low transition preserves both relations using only a maintained private store, previous witness state and recorded callback references. -/
theorem step (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option Key))
    (symbolic : State Key) (actual : ClientState n source KemSK)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start key : PqxdhSecretInputKdf.RootOutput) (cells : List PqxdhFullSecretInputKdf.FullOutput)
    (world : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel)
    (referenced : Referenced memo symbolic)
    (storeReferenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo store)
    (related : Related (fun ref => (⟨memo.roots ref⟩ : ratchet.RatchetChain)) symbolic actual)
    (observed : ∀ ref, some ref ∈ obs → ref ∈ memo.used)
    (server : (RegistrationNativeKemServerState.project (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
      {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) world)})).server =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore memo.roots render store) :
    let opening := RegistrationNativeKemServerState.project (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
      {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) world)})
    let next := step currentScope query reply obs (reference store) (testedDepth currentScope frontend world) (roster opening.beacons) symbolic
    Referenced memo next ∧ Related (fun ref => (⟨memo.roots ref⟩ : ratchet.RatchetChain)) next
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply
        (toObs (fun ref => (⟨memo.roots ref⟩ : ratchet.RatchetChain)) obs) opening actual) := by
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.step_from_store memo store currentScope query reply obs _ _ symbolic referenced storeReferenced observed
  · exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep.step_source memo.roots render store currentScope query reply obs symbolic actual
      privateRoots scalar frontend backend crypto start key cells world related server

#guard_full_output_values step includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.step_from_store,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep.step_source]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoLow.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoLow.step
