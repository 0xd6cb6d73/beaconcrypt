-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResourcesKem
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-! The exact CTX component of the public resource certificate. Original probing-client hash, seal, raw-opening and cumulative plaintext bills retain their public coordinates, and candidates are counted on the SAME raw ctxRun result. The accepted F29 endpoints supply all facts from the original live-read/public budget, without a new generic count or uniform-coin premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute (ctxClient ctxRun ctxCands)
open RegistrationNativePlatformPublicAdapterLiveFsCtxBounds (qHash qSeal qRaw qBytes)
open RegistrationNativePlatformPublicAdapterLiveFsHandleCands (qCand)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds

variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)

def CtxResources (qRead : Nat) (target : Session budget) (winning : Bool) : Prop :=
  ∀ (index : Fin (budget.accept + budget.finish))
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (depth : Nat),
    depth < RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget →
    let client := ctxClient (n := n) configuration target identityIndex identifier rng previous bounds adversary
      index direction depth filter guess winning
    client.IsQueryBoundP HashRoute (qHash budget qRead) ∧
      client.IsQueryBoundP (TargetClass SourceSeal) (qSeal budget) ∧
      client.IsQueryBoundP (TargetClass IsRawQuery) (qRaw budget) ∧
      PlaintextBound client (qBytes bounds budget) ∧
      ∀ result ∈ support (ctxRun (n := n) configuration target identityIndex identifier rng previous bounds adversary
        index direction depth winning), (ctxCands target index result).length ≤ qCand budget qRead

theorem ctx_resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    CtxResources (n := n) configuration bounds adversary budget filter guess identityIndex identifier rng previous qRead target winning := by
  intro index direction depth _depthBound
  have work := RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds (n := n)
    configuration target identityIndex identifier rng previous bounds adversary index direction depth filter guess winning qRead bounded
  exact ⟨work.1, work.2.1, work.2.2.1, work.2.2.2,
    RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth winning qRead bounded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.CtxResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.CtxResources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.CtxResources excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.ctx_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.ctx_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.ctx_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot]
