-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBills
/-! Forwarding the actual keyed probe to the original INIT interface preserves the same internally proved client bill in every World. The accepted INIT resource theorems therefore have no caller work-bound obligation. -/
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


open RegistrationNativePlatformPublicAdapterLiveFsStartHop (clientBill world_work_bound)

/-- The exact forwarded actual probe preserves the same source-AST bill in every original core world. -/
theorem core_work_bound (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    ∀ world, (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl cfg.setup.source world
        (stopAt target index) + CellService.coins)
      (coreWork cfg target index bounds previous ready adversary)).IsTotalQueryBound
        (clientBill cfg target index bounds previous ready adversary) :=
  CellService.targetProbe_core_queries cfg.setup.source (stopAt target index)
    ⟨.serverToBeacon, Nat.one_ne_zero⟩ CellService.coins
    (tposAt cfg.setup.source.crypto budget target index)
    (handleClient cfg index.val target bounds previous ready adversary)
    (clientBill cfg target index bounds previous ready adversary)
    (fun world => world_work_bound cfg.setup.source world (stopAt target index)
      (handleClient cfg index.val target bounds previous ready adversary))

/-- The exact INIT decision observer or alias tester, with the actual keyed public decision retained. -/
noncomputable def initObserver (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool) : FullObserver Unit :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reductionObserver cfg.setup.source
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed cfg.setup.source CellService.coins
      (coreWork cfg target index bounds previous ready adversary) (stopAt target index))
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.decision cfg.setup.source
      (CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1))
    (fun point => candsAt budget target index point.1) forTester

/-- Both actual INIT reductions charge two challenge calls, the root32 draw, unchanged client work, and the original six candidates per read. -/
theorem init_reduction_queries (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) :
    (∀ forTester, let observe := (initObserver cfg target index bounds previous ready adversary
        filter guess winning selector forTester)
      (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
        IsHmacChallengeQuery 2 ∧
      (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
        PqxdhFullSecretInputKdf.IsHmacUniformQuery
          (32 + clientBill cfg target index bounds previous ready adversary)) ∧
    (∀ context child point, point ∈ support
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.continuation
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed cfg.setup.source CellService.coins
          (coreWork cfg target index bounds previous ready adversary) (stopAt target index)) context child) →
      (RawCtxFullPreimageTester.evaluate child (candsAt budget target index point.1)).IsTotalQueryBound
        (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)) :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.reduction_queries cfg.setup.source CellService.coins
    (coreWork cfg target index bounds previous ready adversary) (stopAt target index) _ _ _
    (clientBill cfg target index bounds previous ready adversary)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (core_work_bound cfg target index bounds previous ready adversary)
    (core_bounded cfg target index bounds previous ready adversary qRead respects)

/-- Every challenger world of both actual INIT observers retains the exact root32 and same internally bounded client work. -/
theorem init_challenger_queries (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) (forTester : Bool) :
    let observe := (initObserver cfg target index bounds previous ready adversary filter guess winning selector forTester)
    (extractRealGame cfg.setup.hmac PqxdhServerAuthKeySchedule.uniform32
      (fullExtractReduction cfg.setup.hmac .initial observe)).IsTotalQueryBound
        (32 + clientBill cfg target index bounds previous ready adversary) ∧
    (extractUniformGame PqxdhServerAuthKeySchedule.uniform32
      (fullExtractReduction cfg.setup.hmac .initial observe)).IsTotalQueryBound
        (32 + (64 + clientBill cfg target index bounds previous ready adversary)) ∧
    (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe)).IsTotalQueryBound
        (64 + (32 + clientBill cfg target index bounds previous ready adversary)) ∧
    (hmacPrfRandomGame (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe)).IsTotalQueryBound
        (32 + (64 + (64 + clientBill cfg target index bounds previous ready adversary))) ∧
    (independentFullGame PqxdhServerAuthKeySchedule.uniform32 observe).IsTotalQueryBound
        (32 + (76 + clientBill cfg target index bounds previous ready adversary)) :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.challenger_queries cfg.setup.hmac cfg.setup.source
    CellService.coins (coreWork cfg target index bounds previous ready adversary) (stopAt target index) _ _ _
    (clientBill cfg target index bounds previous ready adversary)
    (core_work_bound cfg target index bounds previous ready adversary) forTester

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.core_work_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.core_work_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.init_reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.init_reduction_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.init_challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.init_challenger_queries
