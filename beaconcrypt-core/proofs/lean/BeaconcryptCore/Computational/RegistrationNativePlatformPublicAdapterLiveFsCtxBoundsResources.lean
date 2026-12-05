-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsRecord
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds

/-! The original record challenger supplies its complete public class bill internally through literal startup. Test and Fresh retain ONE chosen send; no endpoint caller supplies a backend or whole-run resource certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A : Type}
variable {base : OracleSpec I}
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
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (fresh : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)
variable [AdapterServerConstructorPrimitive.Standard]

variable (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (winning : Bool)

/-- Candidate probes add exactly the internally bounded raw-support candidate allowance to hashes, and preserve seals, raw queries and submitted plaintext bytes. -/
theorem bounds (qRead : Nat)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication)) :
    let client := ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning
    client.IsQueryBoundP HashRoute (qHash budget qRead) ∧
      client.IsQueryBoundP (TargetClass SourceSeal) (qSeal budget) ∧
      client.IsQueryBoundP (TargetClass IsRawQuery) (qRaw budget) ∧ PlaintextBound client (qBytes fresh budget) := by
  dsimp only
  have raw := run_bounds (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth winning qRead respects
  unfold ctxClient
  refine ⟨RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound _ _ _ _ _ raw.1
    (cands_slot configuration target identityIndex identifier rng previous fresh adversary index direction depth winning qRead respects),
    RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_seal_bound _ _ _ _ raw.2.1,
    RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_raw_bound _ _ _ _ raw.2.2.1,
    RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_plaintext_bound _ _ _ _ raw.2.2.2⟩

/-- Local validation integration preserves the fixed target decoder and all four exact bills. The original uniform-coin allowance stays an explicit local hook; no endpoint infers it. -/
theorem validation_resources_of (qRead : Nat)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects .P budget qRead (adversary publication))
    (qCoins : Nat)
    (coins : (ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning).IsQueryBoundP UniformRoute qCoins) :
    AdaptiveCtxFullOutputResourceBounds.ValidationResources ctxDecode setup.source.crypto
      (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
        (ctxClient (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning))
      qCoins (qHash budget qRead) (qSeal budget) (qRaw budget) (qBytes fresh budget) := by
  have resources := bounds (n := n) configuration target identityIndex identifier rng previous fresh adversary index direction depth filter guess winning qRead respects
  have classes := decision_budgets setup.source.crypto _ qCoins (qHash budget qRead) (qSeal budget) (qRaw budget)
    coins resources.1 resources.2.1 resources.2.2.1
  exact AdaptiveCtxFullOutputResourceBounds.validation_resources ctxDecode setup.source.crypto _
    qCoins (qHash budget qRead) (qSeal budget) (qRaw budget) (qBytes fresh budget)
    classes.1 classes.2.1 classes.2.2.1 classes.2.2.2
    (decision_plaintext_bound setup.source.crypto _ _ resources.2.2.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.validation_resources_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.validation_resources_of

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.run_bounds,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.cands_slot,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_hash_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.probing_plaintext_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.validation_resources_of includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bounds,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds.decision_budgets,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownBounds.decision_plaintext_bound,
  BeaconcryptCore.Computational.AdaptiveCtxFullOutputResourceBounds.validation_resources]
