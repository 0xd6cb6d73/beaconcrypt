-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceHeadIndex
import BeaconcryptCore.Computational.PqxdhEnvironmentForward
/-! The approved same-run private-index case derives constructor separation from the actual initialized observer in every fixed World. Equal rendered bytes never change its original index tag or selected root constructor. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open PqxdhSecretInputKdf (RootOutput)
variable {n N : Nat} {source : RegistrationNativeMldsa.Source}
variable {P KemSK E I Value R : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

/-- For every actual initialized same-run result, the private selected index marks exactly the erased root head; every different index excludes that constructor, for all root bytes. -/
theorem separate_indices (index : Fin N) {budget : PqxdhDeploymentInterface.Budget}
    (target : Session budget) (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (world : CellService.World) (stop : Direction → Nat)
    (result : Value × ClientStateO n source P KemSK)
    (supported : result ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
      (initializedObserver cfg index.val target bounds previous ready adversary)))
    (root : RootOutput) :
    (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf N
        (result.1, projectClientO cfg root result.2) = some index ↔ HeadRootH (eraseClientO result.2).1) ∧
    ∀ other : Fin N, other ≠ index →
      (RegistrationNativePlatformPublicAdapterLiveFsRootSplit.indexOf N
        (result.1, projectClientO cfg root result.2) = some other → ¬ HeadRootH (eraseClientO result.2).1) := by
  have original := (PqxdhDeploymentEnvironment.support_simulateQ_subset
    (CellService.impl cfg.setup.source world stop + CellService.coins)
    (initializedObserver cfg index.val target bounds previous ready adversary)) supported
  have selected := initialized_head_index cfg index target bounds previous ready adversary result original root
  refine ⟨selected, ?_⟩
  intro other different found rooted
  exact different (Option.some.inj (found.symm.trans (selected.mpr rooted)))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.separate_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.separate_indices
