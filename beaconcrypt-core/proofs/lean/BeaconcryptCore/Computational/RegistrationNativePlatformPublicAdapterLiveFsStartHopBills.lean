-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopFinite
/-! The actual first-cell observers obtain their coin budget from the fixed unprobed client AST, uniformly over every surrogate World. The final probe and bookkeeping add no interpreted coin queries. -/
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


/-- An internally proved source-AST bill for the actual unprobed initialized client. -/
noncomputable def clientBill (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) : Nat :=
  intrinsicBill (handleClient cfg index.val target bounds previous ready adversary)

/-- The complete observer, including the same-world key probe, has the internally derived bill in every context and child. -/
theorem client_observed_bound (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context × RawCtxSelectedParentEntry.Entry)
    (child : FullOutput) :
    (observed cfg.setup.source direction CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)
      context child).IsTotalQueryBound (clientBill cfg target index bounds previous ready adversary) := by
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  exact CellService.targetProbe_queries cfg.setup.source (observedWorld direction context.1 child)
    (stopAt target index) CellService.coins (tposAt cfg.setup.source.crypto budget target index)
    (handleClient cfg index.val target bounds previous ready adversary) _
    (world_work_bound cfg.setup.source (observedWorld direction context.1 child) (stopAt target index)
      (handleClient cfg index.val target bounds previous ready adversary))

/-- Actual I/K candidates also satisfy the observer's conditional hidden-zero sublist bound. -/
theorem client_observed_bounded (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ∀ context child point, point ∈ support (observed cfg.setup.source direction CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index) context child) →
      (hiddenCands direction
        (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
        (fun point => candsAt budget target index point.1) point).length ≤
        RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead :=
  observed_bounded cfg.setup.source direction CellService.coins
    (clientWork cfg target index bounds previous ready adversary) (stopAt target index) _ _ _
    (client_bounded cfg target index bounds previous ready adversary qRead respects (stopAt target index))

/-- The exact decision observer or alias tester used in the six-term client loss. -/
noncomputable def clientObserver (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) (selector : HPoint n source P KemSK Value → Bool)
    (forTester : Bool) : PqxdhFullSecretInputKdf.FullObserver (Context × RawCtxSelectedParentEntry.Entry) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reductionObserver cfg.setup.source
    (observed cfg.setup.source direction CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index))
    (restOk cfg.setup.source direction
      (CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (candsAt budget target index))
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1))
    (hiddenCands direction
      (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
      (fun point => candsAt budget target index point.1)) forTester

/-- Both actual constructed reductions use two challenge calls, the exact sampler/parent/client coin bill, and six candidates per original read. -/
theorem client_reduction_queries (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (opposite qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (selector : HPoint n source P KemSK Value → Bool) :
    (∀ forTester, let observe := (clientObserver cfg target index bounds previous ready adversary
        direction filter guess winning selector forTester)
      (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext opposite) parentAddress)
        observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
      (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext opposite) parentAddress)
        observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery
          (((64 + 76 * opposite) + 76) + clientBill cfg target index bounds previous ready adversary)) ∧
    (∀ context child point, point ∈ support (observed cfg.setup.source direction CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index) context child) →
      (RawCtxFullPreimageTester.evaluate child (hiddenCands direction
        (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
        (fun point => candsAt budget target index point.1) point)).IsTotalQueryBound
          (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reduction_queries cfg.setup.source
    (sampleContext opposite) parentAddress
    (observed cfg.setup.source direction CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)) _ _
    (64 + 76 * opposite) (clientBill cfg target index bounds previous ready adversary)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (sample_context_queries opposite)
    (client_observed_bound cfg target index bounds previous ready adversary direction)
    (client_observed_bounded cfg target index bounds previous ready adversary direction qRead respects)

/-- Every challenger world of both actual observers charges the same explicit sampler, discarded parent and internally bounded client. -/
theorem client_challenger_queries (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (opposite : Nat) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) (selector : HPoint n source P KemSK Value → Bool)
    (forTester : Bool) :
    let observe := (clientObserver cfg target index bounds previous ready adversary
      direction filter guess winning selector forTester)
    let joint := RawCtxSelectedParentSecrecy.joint (sampleContext opposite) parentAddress
    (extractRealGame cfg.setup.hmac joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
      (((64 + 76 * opposite) + 76) + clientBill cfg target index bounds previous ready adversary) ∧
    (extractUniformGame joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
      (((64 + 76 * opposite) + 76) + (64 + clientBill cfg target index bounds previous ready adversary)) ∧
    (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
      (64 + (((64 + 76 * opposite) + 76) + clientBill cfg target index bounds previous ready adversary)) ∧
    (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
      (((64 + 76 * opposite) + 76) + (64 + (64 + clientBill cfg target index bounds previous ready adversary))) ∧
    (RawCtxSelectedParentSecrecy.random (sampleContext opposite) parentAddress observe).IsTotalQueryBound
      (((64 + 76 * opposite) + 76) + (76 + clientBill cfg target index bounds previous ready adversary)) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.challenger_queries cfg.setup.source cfg.setup.hmac
    (sampleContext opposite) parentAddress
    (observed cfg.setup.source direction CellService.coins
      (clientWork cfg target index bounds previous ready adversary) (stopAt target index)) _ _
    (64 + 76 * opposite) (clientBill cfg target index bounds previous ready adversary)
    (sample_context_queries opposite)
    (client_observed_bound cfg target index bounds previous ready adversary direction) forTester

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientBill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_observed_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_observed_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_observed_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_observed_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientObserver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientObserver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_reduction_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_reduction_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_challenger_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.client_challenger_queries
