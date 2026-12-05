-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceProbe
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopSchedules
/-! The first-cell observer runs the actual initialized Handle client and final same-world target-material probe. Its candidate count is discharged from the original public resource premise in every World, including the observer's surrogate World. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime handleClient)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (HPoint tposAt candsAt okAt spanAt)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- The exact actual work followed by the accepted target-material probe, retaining the whole HPoint. -/
noncomputable def clientWork (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :=
  CellService.targetProbe (tposAt cfg.setup.source.crypto budget target index)
    (handleClient cfg index.val target bounds previous ready adversary)

/-- The actual probed client has the original six-per-read candidate bound in every World and stop schedule. -/
theorem client_bounded (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (stop : Direction → Nat) :
    ∀ world point, point ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        (clientWork cfg target index bounds previous ready adversary)) →
      (candsAt budget target index point.1).length ≤
        RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead :=
  CellService.targetProbe_bounded cfg.setup.source stop CellService.coins
    (tposAt cfg.setup.source.crypto budget target index)
    (handleClient cfg index.val target bounds previous ready adversary) (candsAt budget target index)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (fun world point supported => RegistrationNativePlatformPublicAdapterLiveFsHandleCands.cands_bound
      cfg target index bounds previous ready adversary qRead respects CellService.coins world stop point supported)

/-- The six original core terms for the exact probed Handle client at constant-one stops. -/
noncomputable def clientLoss (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (opposite qRead : Nat) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) (selector : HPoint n source P KemSK Value → Bool) : ℝ :=
  coreLoss cfg.setup.source cfg.setup.hmac direction CellService.coins
    (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
    (CellService.okTarget
      (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
      (candsAt budget target index))
    (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
    (fun point => candsAt budget target index point.1) opposite
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)

/-- The complete actual client first-cell hop needs only source correctness and the original public resource premise. -/
theorem client_hop (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (correct : SourceFullCorrect cfg.setup.source cfg.setup.hmac)
    (direction : Direction) (opposite qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) :
    (CellService.game cfg.setup.source (CellService.cells (counts direction 0 opposite)) CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
      (CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1)).boolDistance
    (CellService.game cfg.setup.source (CellService.cells (counts direction 1 opposite)) CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
      (CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1)) ≤
    clientLoss cfg target index bounds previous ready adversary direction opposite qRead filter guess winning selector :=
  cell_hop cfg.setup.source cfg.setup.hmac correct direction CellService.coins
    (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
    (by exact Nat.zero_lt_one) _ _ _ opposite _
    (client_bounded cfg target index bounds previous ready adversary qRead respects (stopAt target index))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_hop
