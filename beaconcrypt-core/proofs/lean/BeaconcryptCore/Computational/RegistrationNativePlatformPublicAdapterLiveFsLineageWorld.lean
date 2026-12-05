-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldStops
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellLoss
/-! The original keyed source event splits exactly by direction and depth. Partitions are first proved at one common stop; only afterward is each exact-depth summand transported to its prescribed stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom stopAt)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCell (initialPart)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (depthBound)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type} {base : OracleSpec I}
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
    (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)

/-- The one-cell initial event is exactly the finite sum of normalized exact-direction/depth events. -/
theorem record_split (target : Session budget) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    𝒟[initialPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning] {true} =
    ∑ direction, ∑ depth ∈ Finset.range (depthBound budget),
      𝒟[atDepth (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index direction 0 depth winning] {true} := by
  have common := common_record_split (n := n) configuration identityIndex identifier rng bounds adversary budget
    filter guess previous target index winning (CellService.cells (fun _ => 1)) (stopAt target index)
  calc
    𝒟[initialPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning] {true} =
      ∑ direction, ∑ depth ∈ Finset.range (depthBound budget),
        𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
          target index winning (CellService.cells (fun _ => 1)) (stopAt target index)
          (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true} := by
      unfold initialPart
      rw [Fintype.sum_prod_type] at common
      refine common.trans ?_
      refine Finset.sum_congr rfl fun direction _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun depth =>
        𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
          target index winning (CellService.cells (fun _ => 1)) (stopAt target index)
          (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true})
        (depthBound budget)
    _ = _ := by
      refine Finset.sum_congr rfl fun direction _ => ?_
      refine Finset.sum_congr rfl fun depth _ => ?_
      rw [atDepth, sampler_zero]
      exact initial_exact_stop (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess
        previous target index winning (CellService.cells (fun _ => 1)) direction depth

/-- An above event splits at its common lower stop, then each exact-depth part raises to its own normalized stop. -/
theorem above_split (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (stage lower : Nat) (winning : Bool) (_within : lower ≤ depthBound budget) :
    𝒟[above (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index direction stage lower winning] {true} =
    ∑ depth ∈ Finset.Ico lower (depthBound budget),
      𝒟[atDepth (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index direction stage depth winning] {true} := by
  have common := common_interval_split (n := n) configuration identityIndex identifier rng bounds adversary budget
    filter guess previous target index winning
    (CellService.cells (fun other => if other = direction then stage + 1 else 1)) (stopFrom direction lower)
    direction lower
  calc
    𝒟[above (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index direction stage lower winning] {true} =
      ∑ depth ∈ Finset.Ico lower (depthBound budget),
        𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
          target index winning (CellService.cells (fun other => if other = direction then stage + 1 else 1))
          (stopFrom direction lower)
          (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true} := by
      unfold above
      refine common.trans ?_
      exact Finset.sum_coe_sort (Finset.Ico lower (depthBound budget)) (fun depth =>
        𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
          target index winning (CellService.cells (fun other => if other = direction then stage + 1 else 1))
          (stopFrom direction lower)
          (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true})
    _ = _ := by
      refine Finset.sum_congr rfl fun depth member => ?_
      unfold atDepth
      exact exact_stop_raise (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess
        previous target index winning (CellService.cells (fun other => if other = direction then stage + 1 else 1))
        direction lower depth (Finset.mem_Ico.mp member).1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.record_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.record_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above_split
