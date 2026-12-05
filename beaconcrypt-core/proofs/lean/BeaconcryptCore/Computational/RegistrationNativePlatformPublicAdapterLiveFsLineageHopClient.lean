-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBills
/-! The selected-lineage work is the actual initialized Handle client followed by its same-world target probe. The all-World candidate and intrinsic work bounds are transported internally for every eager selected list and every stop schedule. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime handleClient)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (HPoint tposAt candsAt okAt spanAt)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context worldOf clientWork clientBill world_work_bound)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Translate the exact actual probed client, preserving the complete HPoint and final probe reply. -/
noncomputable def translatedClient (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) :=
  simulateQ (route direction) (clientWork cfg target index bounds previous ready adversary)

/-- I/K internally bounds the actual translated candidates for every arbitrary eager selected list. -/
theorem translated_bounded (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (stop : Direction → Nat)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ∀ (cells : List FullOutput) point, point ∈ support
      (simulateQ (lineageImpl cfg.setup.source start cells (stop direction) +
        otherImpl cfg.setup.source direction context stop CellService.coins)
        (translatedClient cfg target index bounds previous ready adversary direction)) →
      (candsAt budget target index point.1).length ≤
        RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  intro cells point supported
  rw [translatedClient, route_run] at supported
  exact RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_bounded
    cfg target index bounds previous ready adversary qRead respects stop
    (worldOf direction context start cells) point supported

/-- The exact intrinsic unprobed-client bill also bounds the interpreted translated work; the final probe adds zero. -/
theorem translated_work_bound (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (cells : List FullOutput)
    (stop : Direction → Nat) :
    (simulateQ (lineageImpl cfg.setup.source start cells (stop direction) +
      otherImpl cfg.setup.source direction context stop CellService.coins)
      (translatedClient cfg target index bounds previous ready adversary direction)).IsTotalQueryBound
        (clientBill cfg target index bounds previous ready adversary) := by
  rw [translatedClient, route_run]
  exact CellService.targetProbe_queries cfg.setup.source (worldOf direction context start cells)
    stop CellService.coins (tposAt cfg.setup.source.crypto budget target index)
    (handleClient cfg index.val target bounds previous ready adversary) _
    (world_work_bound cfg.setup.source (worldOf direction context start cells) stop
      (handleClient cfg index.val target bounds previous ready adversary))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.translatedClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.translatedClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.translated_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.translated_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.translated_work_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.translated_work_bound
