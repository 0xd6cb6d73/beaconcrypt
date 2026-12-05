-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceCore
/-! The actual initialized Handle client and final keyed probe are forwarded to the unchanged INIT core. The original read allowance supplies every-world candidate bounds internally, and the prescribed stop protects the hidden root. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (clientWork)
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


/-- The exact probed actual client forwarded through the original core bridge. -/
noncomputable def coreWork (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :=
  simulateQ CellService.toCore (clientWork cfg target index bounds previous ready adversary)

/-- The original I/K candidate certificate applies after the exact positive-stop core forwarding. -/
theorem core_bounded (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ∀ world point, point ∈ support (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl cfg.setup.source world
        (stopAt target index) + CellService.coins)
      (coreWork cfg target index bounds previous ready adversary)) →
      (candsAt budget target index point.1).length ≤
        RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead :=
  CellService.targetProbe_core_bounded cfg.setup.source (stopAt target index)
    ⟨.serverToBeacon, Nat.one_ne_zero⟩ CellService.coins
    (tposAt cfg.setup.source.crypto budget target index)
    (handleClient cfg index.val target bounds previous ready adversary) (candsAt budget target index)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (fun world point supported => RegistrationNativePlatformPublicAdapterLiveFsHandleCands.cands_bound
      cfg target index bounds previous ready adversary qRead respects CellService.coins world
      (stopAt target index) point supported)

/-- The original INIT-domain loss at the exact forwarded actual probed client, retaining its key decision. -/
noncomputable def initClientLoss (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (qRead : Nat) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (winning : Bool) (selector : HPoint n source P KemSK Value → Bool) : ENNReal :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss cfg.setup.source cfg.setup.hmac
    CellService.coins (coreWork cfg target index bounds previous ready adversary) (stopAt target index)
    (CellService.okTarget
      (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
      (candsAt budget target index))
    (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
    (fun point => candsAt budget target index point.1)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)

/-- The actual production-to-independent-initializer step is the unchanged accepted init_core instance. -/
theorem client_init_hop (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (correct : SourceFullCorrect cfg.setup.source cfg.setup.hmac) (qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (winning : Bool) (selector : HPoint n source P KemSK Value → Bool) :
    ENNReal.ofReal ((CellService.game cfg.setup.source (CellService.production cfg.setup.source) CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
      (CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1)).boolDistance
    (CellService.game cfg.setup.source CellService.initial CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
      (CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1))) ≤
    initClientLoss cfg target index bounds previous ready adversary qRead filter guess winning selector := by
  rw [CellService.game_core cfg.setup.source _ _ _ _ ⟨.serverToBeacon, Nat.one_ne_zero⟩,
    CellService.game_core cfg.setup.source _ _ _ _ ⟨.serverToBeacon, Nat.one_ne_zero⟩]
  exact RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core cfg.setup.source cfg.setup.hmac correct
    CellService.coins (coreWork cfg target index bounds previous ready adversary) (stopAt target index) _ _ _ _
    (core_bounded cfg target index bounds previous ready adversary qRead respects)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.coreWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.coreWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.core_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.core_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initClientLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initClientLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.client_init_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.client_init_hop
