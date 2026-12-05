-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldGame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldDefinitions
/-! The exact common-stop partitions retain the literal physical startup, all failed Ready branches and the same single Prepared sample. Public position coverage is discharged by the original witness API in every hybrid. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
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

/-- At any common sampler and stop, the original source Handle event partitions by its finite public position. -/
theorem common_record_split (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp CellService.World) (stop : Direction → Nat) :
    𝒟[handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample stop] {true} =
    ∑ choice : Direction × Fin (RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget),
      𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index winning sample stop (fun point => decide
          (tposAt setup.source.crypto budget target index point = some (choice.1, choice.2.val)))] {true} := by
  simp only [handleGame, handleGameAt, Bool.and_true]
  refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind _ _ _ fun packet _ => ?_
  cases selected : packet.val.1.ready with
  | none => simp
  | some ready =>
    refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind _ _ _ fun prepared _ => ?_
    exact record_game_split setup.source sample CellService.coins
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient
        (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
          configuration ready.initial.created ready.initial.credential target prepared)
        index.val target bounds previous ready adversary) stop
      (okAt setup.source.crypto budget filter guess target index winning)
      (fun direction point => spanAt setup.source.crypto budget target index direction point)
      (candsAt budget target index) (tposAt setup.source.crypto budget target index)
      (RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget)
      (fun point accepted => okAt_tpos setup.source.crypto budget filter guess target index winning point accepted)

/-- The literal source above selector partitions at one common stop, with every failed startup retained. -/
theorem common_interval_split (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp CellService.World) (stop : Direction → Nat)
    (direction : Direction) (lower : Nat) :
    𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample stop (fun point => (tposAt setup.source.crypto budget target index point).any
        (fun selected => decide (selected.1 = direction ∧ lower ≤ selected.2)))] {true} =
    ∑ choice : ↥(Finset.Ico lower (RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget)),
      𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index winning sample stop (fun point => decide
          (tposAt setup.source.crypto budget target index point = some (direction, choice.val)))] {true} := by
  unfold handleGameAt
  refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind _ _ _ fun packet _ => ?_
  cases selected : packet.val.1.ready with
  | none => simp
  | some ready =>
    refine RegistrationNativePlatformPublicAdapterLiveFsSkeleton.split_bind _ _ _ fun prepared _ => ?_
    exact interval_game_split setup.source sample CellService.coins
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient
        (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
          configuration ready.initial.created ready.initial.credential target prepared)
        index.val target bounds previous ready adversary) stop
      (okAt setup.source.crypto budget filter guess target index winning)
      (fun direction point => spanAt setup.source.crypto budget target index direction point)
      (candsAt budget target index) (tposAt setup.source.crypto budget target index) direction lower
      (RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound budget)
      (fun point accepted => okAt_tpos setup.source.crypto budget filter guess target index winning point accepted)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.common_record_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.common_record_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.common_interval_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.common_interval_split
