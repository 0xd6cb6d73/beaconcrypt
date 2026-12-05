-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldDefinitions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
/-! After a common-stop partition, each exact-position summand is transported to its prescribed deeper stop. Schedule order and eligible spans are derived internally from the same public selector. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom stopAt)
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

/-- The exact-position selector internally supplies every span required to raise its stop. -/
theorem exact_stop_raise (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp CellService.World) (direction : Direction)
    (lower depth : Nat) (ordered : lower ≤ depth) :
    𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample (stopFrom direction lower)
      (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true} =
    𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample (stopFrom direction depth)
      (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true} := by
  have raised := RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_raise (n := n)
    configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
    sample (stopFrom direction lower) (stopFrom direction depth)
    (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom_mono direction ordered)
    (fun point accepted other => by
      have selected := of_decide_eq_true ((Bool.and_eq_true_iff.mp accepted).2)
      exact (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.tpos_span setup.source.crypto budget
        target index point direction depth selected other).ge)
  simpa only [prEvent_eq_evalDist_singleton] using raised

/-- Initial constant-one protection raises to the exact selected depth after the partition. -/
theorem initial_exact_stop (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp CellService.World) (direction : Direction) (depth : Nat) :
    𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample (stopAt target index)
      (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true} =
    𝒟[handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample (stopFrom direction depth)
      (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))] {true} := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom_zero target index direction] using
    exact_stop_raise (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning sample direction 0 depth (Nat.zero_le depth)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.exact_stop_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.exact_stop_raise

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.initial_exact_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.initial_exact_stop
