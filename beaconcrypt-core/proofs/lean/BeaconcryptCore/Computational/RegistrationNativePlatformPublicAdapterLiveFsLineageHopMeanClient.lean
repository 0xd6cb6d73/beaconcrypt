-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopFixed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopStartup
/-! The actual keyed lineage games retain the original independent root/opposite context and selected start. Their unchanged conditional six-term loss is averaged once over those same draws. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context counts sampleContext meanLoss clientWork)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient
  RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientWork

/-- The original independent root/opposite/start draws followed by the actual fixed-context lineage game. -/
noncomputable def clientGame (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (j count : Nat) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) : ProbComp Bool := do
  let context ← sampleContext 1
  let start ← $ᵗ RootOutput
  fixedGame cfg target index bounds previous ready adversary direction context start j count filter guess winning

/-- The six exact conditional terms averaged once over the same root/opposite/start draws. -/
noncomputable def clientLoss (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (j qRead : Nat) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) : ENNReal :=
  meanLoss (sampleContext 1) (fun context => meanLoss ($ᵗ RootOutput) (fun start => ENNReal.ofReal
    (fixedLoss cfg target index bounds previous ready adversary direction context start j qRead filter guess winning)))

/-- The literal actual probed cell game has exactly this joint lineage distribution, keeping the key and above selector. -/
theorem client_cells (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (direction : Direction) (j count : Nat) (filter : RegistrationNativeLorEvents.Filter Value)
    (guess : Value → Bool) (winning : Bool) :
    EvalDistEq
      (CellService.game cfg.setup.source (CellService.cells (counts direction count 1)) CellService.coins
        (clientWork cfg target index bounds previous ready adversary) (stopFrom direction (j + 1))
        (CellService.okTarget
          (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point &&
            (tposAt cfg.setup.source.crypto budget target index point).any
              (fun selected => decide (selected.1 = direction ∧ j + 1 ≤ selected.2)))
          (candsAt budget target index))
        (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
        (fun point => candsAt budget target index point.1))
      (clientGame cfg target index bounds previous ready adversary direction j count filter guess winning) := by
  unfold clientGame fixedGame clientOk translatedClient
  have generic := cells_lineage (Other := unifSpec)
    (Result := HPoint n source P KemSK Value × Option Material) cfg.setup.source direction count 1 (stopFrom direction (j + 1)) CellService.coins
    (clientWork cfg target index bounds previous ready adversary)
    (CellService.okTarget
      (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point &&
        (tposAt cfg.setup.source.crypto budget target index point).any
          (fun selected => decide (selected.1 = direction ∧ j + 1 ≤ selected.2)))
      (candsAt budget target index))
    (fun d point => spanAt cfg.setup.source.crypto budget target index d point.1)
    (fun point => candsAt budget target index point.1)
  exact generic

/-- The original root/opposite/start draws average the exact six conditional terms once. -/
theorem client_hop (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish)) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (correct : SourceFullCorrect cfg.setup.source cfg.setup.hmac)
    (direction : Direction) (j qRead : Nat)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool) :
    ENNReal.ofReal ((clientGame cfg target index bounds previous ready adversary direction j (j + 1)
      filter guess winning).boolDistance
      (clientGame cfg target index bounds previous ready adversary direction j (j + 2) filter guess winning)) ≤
    clientLoss cfg target index bounds previous ready adversary direction j qRead filter guess winning := by
  unfold clientGame clientLoss meanLoss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro context _contextSupported
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro start _startSupported
  exact ENNReal.ofReal_le_ofReal (fixed_hop cfg target index bounds previous ready adversary correct
    direction context start j qRead respects filter guess winning)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.clientGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.clientGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.clientLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.clientLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.client_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.client_cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.client_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.client_hop
