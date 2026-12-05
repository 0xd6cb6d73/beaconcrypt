-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopFixed
/-! Both fixed-context reductions retain the actual initialized-client work bill for every observer surrogate. Only the selected prior cells and discarded parent add uniform calls; the target probe and bookkeeping add none. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context clientBill)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (Cells observed okOf candsOf sampleCells)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- The literal generic lineage observer reruns the complete actual probed client on its realized eager list. -/
noncomputable def fixedObserved (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j : Nat) :=
  observed cfg.setup.source start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction)
    j (stopFrom direction (j + 1) direction)

/-- All actual observer surrogates keep the same internally derived unprobed-client bill. -/
theorem fixed_observed_bound (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j : Nat) :
    ∀ entry child, (fixedObserved cfg target index bounds previous ready adversary direction context start j
      entry child).IsTotalQueryBound (clientBill cfg target index bounds previous ready adversary) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.observed_queries cfg.setup.source start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction)
    j (stopFrom direction (j + 1) direction) (clientBill cfg target index bounds previous ready adversary)
    (fun cells => translated_work_bound cfg target index bounds previous ready adversary direction context start cells
      (stopFrom direction (j + 1)))

/-- Either exact reduction observer appearing in the six-term fixed-context loss. -/
noncomputable def fixedObserver (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j : Nat)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning forTester : Bool) :
    FullObserver (Cells j × RawCtxSelectedParentEntry.Entry) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reductionObserver cfg.setup.source
    (fixedObserved cfg target index bounds previous ready adversary direction context start j)
    (okOf j (clientOk cfg target index direction context j filter guess winning)
      (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
      (fun point => candsAt budget target index point.1))
    (candsOf j (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
      (fun point => candsAt budget target index point.1)) forTester

/-- Both exact observers use two challenge calls, the original prior/parent/client uniform bill and six candidates per read. -/
theorem fixed_reduction_queries (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    (∀ forTester,
      let observe := fixedObserver cfg target index bounds previous ready adversary direction context start j
        filter guess winning forTester
      (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleCells j)
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j)) observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
      (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleCells j)
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j)) observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery
          ((76 * j + 76) + clientBill cfg target index bounds previous ready adversary)) ∧
    (∀ entry child point, point ∈ support
      (fixedObserved cfg target index bounds previous ready adversary direction context start j entry child) →
      (RawCtxFullPreimageTester.evaluate child
        (candsOf j (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
          (fun point => candsAt budget target index point.1) point)).IsTotalQueryBound
        (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.reduction_resources cfg.setup.source start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction)
    (clientOk cfg target index direction context j filter guess winning)
    (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
    (fun point => candsAt budget target index point.1) j (stopFrom direction (j + 1) direction)
    (clientBill cfg target index bounds previous ready adversary)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (fun cells => translated_work_bound cfg target index bounds previous ready adversary direction context start cells
      (stopFrom direction (j + 1)))
    (translated_bounded cfg target index bounds previous ready adversary direction context start
      (stopFrom direction (j + 1)) qRead respects)

/-- Every full challenger of either exact observer has the accepted prior/parent/client uniform bill. -/
theorem fixed_challenger_queries (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j : Nat)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning forTester : Bool) :
    let observe := fixedObserver cfg target index bounds previous ready adversary direction context start j
      filter guess winning forTester
    let joint := RawCtxSelectedParentSecrecy.joint (sampleCells j)
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j)
    (extractRealGame cfg.setup.hmac joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
      ((76 * j + 76) + clientBill cfg target index bounds previous ready adversary) ∧
    (extractUniformGame joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
      ((76 * j + 76) + (64 + clientBill cfg target index bounds previous ready adversary)) ∧
    (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
      (64 + ((76 * j + 76) + clientBill cfg target index bounds previous ready adversary)) ∧
    (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
      ((76 * j + 76) + (64 + (64 + clientBill cfg target index bounds previous ready adversary))) ∧
    (RawCtxSelectedParentSecrecy.random (sampleCells j)
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address cfg.setup.source start j) observe).IsTotalQueryBound ((76 * j + 76) + (76 + clientBill cfg target index bounds previous ready adversary)) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.challenger_resources cfg.setup.source start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction)
    (clientOk cfg target index direction context j filter guess winning)
    (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
    (fun point => candsAt budget target index point.1) cfg.setup.hmac j (stopFrom direction (j + 1) direction)
    (clientBill cfg target index bounds previous ready adversary)
    (fun cells => translated_work_bound cfg target index bounds previous ready adversary direction context start cells
      (stopFrom direction (j + 1))) forTester

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedObserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_observed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_observed_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_reduction_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_challenger_queries
