-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessGames
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopSchedules
/-! Exact-depth and above-depth games run the original keyed Handle client at the prescribed depth-dependent stops, with the same one startup and world sampler. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
/-- Stage zero samples exactly one eager cell in both original directions. -/
theorem sampler_zero (direction : Direction) :
    CellService.cells (fun other => if other = direction then 0 + 1 else 1) =
      CellService.cells (fun _ => 1) := by
  apply congrArg CellService.cells
  funext other
  simp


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

/-- The original public exact-position selector stays inside the keyed decision at its prescribed stop. -/
noncomputable def atDepth (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (stage depth : Nat) (winning : Bool) : ProbComp Bool :=
  handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning (CellService.cells (fun other => if other = direction then stage + 1 else 1))
    (stopFrom direction depth)
    (fun point => decide (tposAt setup.source.crypto budget target index point = some (direction, depth)))

/-- The original above-position selector runs at its common lower-depth stop before any partition. -/
noncomputable def above (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (stage lower : Nat) (winning : Bool) : ProbComp Bool :=
  handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning (CellService.cells (fun other => if other = direction then stage + 1 else 1))
    (stopFrom direction lower)
    (fun point => (tposAt setup.source.crypto budget target index point).any
      (fun selected => decide (selected.1 = direction ∧ lower ≤ selected.2)))


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.sampler_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.sampler_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above
