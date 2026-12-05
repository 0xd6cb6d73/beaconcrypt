-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore
/-! The actual low callback derives symbolic token and tested-depth projections from the restored live state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep (State Related step testedDepth)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic (roster)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore (reference)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK World : Type}

/-- A low callback needs only the actual live reference-store relation, not a caller-supplied token or depth law. -/
theorem step_source (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (render : World → RegistrationServerRootCompiler.Local n)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (currentScope : Option Scope) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) (obs : List (Option RegistrationNativeSecretWord.Key))
    (symbolic : State RegistrationNativeSecretWord.Key) (actual : ClientState n source KemSK)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start key : PqxdhSecretInputKdf.RootOutput) (cells : List PqxdhFullSecretInputKdf.FullOutput)
    (world : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.State RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Kernel)
    (related : Related (fun ref => (⟨roots ref⟩ : ratchet.RatchetChain)) symbolic actual)
    (server : (RegistrationNativeKemServerState.project (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
      {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) world)})).server =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore roots render store) :
    let opening := RegistrationNativeKemServerState.project (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
      {backend with world := (RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic.native (n := n)
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconCtxCell.native crypto start key cells) world)})
    Related (fun ref => (⟨roots ref⟩ : ratchet.RatchetChain))
      (step currentScope query reply obs (reference store) (testedDepth currentScope frontend world) (roster opening.beacons) symbolic)
      (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow currentScope query reply
        (toObs (fun ref => (⟨roots ref⟩ : ratchet.RatchetChain)) obs) opening actual) := by
  apply RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step_restored _ currentScope query reply obs (reference store) symbolic actual
    privateRoots scalar frontend backend crypto start key cells world related
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_related roots render store _ query server

#guard_full_output_values step_source includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step_restored,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.token_related]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep.step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessLiveStep.step_source
