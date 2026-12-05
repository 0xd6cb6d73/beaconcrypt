-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopClient
/-! The fixed-context actual keyed above-depth hop uses the accepted lineage theorem verbatim. Its selected stop is j + 2 and the opposite stop is one, with candidate and work bounds already derived from the actual initialized client. No outer sampler identity is asserted here. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context worldOf)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- The exact original above selector and key test together with root/opposite exclusions. -/
noncomputable def clientOk (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (direction : Direction) (context : Context)
    (j : Nat) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    HPoint n source P KemSK Value × Option Material → Bool :=
  restOk cfg.setup.source direction context
    (CellService.okTarget
      (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point &&
        (tposAt cfg.setup.source.crypto budget target index point).any
          (fun selected => decide (selected.1 = direction ∧ j + 1 ≤ selected.2)))
      (candsAt budget target index))
    (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
    (fun point => candsAt budget target index point.1)

/-- The exact fixed-context lineage game of the actual probed above-depth client. -/
noncomputable def fixedGame (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j count : Nat)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game cfg.setup.source start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction) count
    (stopFrom direction (j + 1) direction)
    (clientOk cfg target index direction context j filter guess winning)
    (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
    (fun point => candsAt budget target index point.1)

/-- Exactly the six accepted lineage-hop terms at the actual fixed-context probed work. -/
noncomputable def fixedLoss (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (context : Context) (start : RootOutput) (j qRead : Nat)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) : ℝ :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hopLoss cfg.setup.source cfg.setup.hmac start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction)
    (clientOk cfg target index direction context j filter guess winning)
    (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
    (fun point => candsAt budget target index point.1) j (stopFrom direction (j + 1) direction)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)

/-- The original generic lineage hop applies verbatim; all list bounds and the prescribed strict stop are internal. -/
theorem fixed_hop (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (correct : SourceFullCorrect cfg.setup.source cfg.setup.hmac)
    (direction : Direction) (context : Context) (start : RootOutput) (j qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    (fixedGame cfg target index bounds previous ready adversary direction context start j (j + 1)
      filter guess winning).boolDistance
    (fixedGame cfg target index bounds previous ready adversary direction context start j (j + 2)
      filter guess winning) ≤
    fixedLoss cfg target index bounds previous ready adversary direction context start j qRead filter guess winning :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hop_bound cfg.setup.source start
    (otherImpl cfg.setup.source direction context (stopFrom direction (j + 1)) CellService.coins)
    (translatedClient cfg target index bounds previous ready adversary direction)
    (clientOk cfg target index direction context j filter guess winning)
    (fun point => spanAt cfg.setup.source.crypto budget target index direction point.1)
    (fun point => candsAt budget target index point.1) cfg.setup.hmac correct j
    (stopFrom direction (j + 1) direction) (by simp [stopFrom])
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (translated_bounded cfg target index bounds previous ready adversary direction context start
      (stopFrom direction (j + 1)) qRead respects)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.clientOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.clientOk

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixedLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.fixed_hop
