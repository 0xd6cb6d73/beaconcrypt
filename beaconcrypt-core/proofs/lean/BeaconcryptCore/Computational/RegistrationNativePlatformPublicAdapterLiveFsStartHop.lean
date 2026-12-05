-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBills
/-! The first eager cell of either actual live forward-secrecy lineage is replaced under the prescribed constant-one stops. The original probed handle game and all startup failures remain intact; the loss is exactly the six-term conditional core loss averaged over the common source startup. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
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



/-- Replace selected lineage prefix zero by one while the other lineage is unchanged, at the original keyed probed handle game. -/
theorem start_hop (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (direction : Direction) (opposite qRead : Nat)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects
      .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning (CellService.cells (counts direction 0 opposite)) (stopAt target index)).boolDistance
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning (CellService.cells (counts direction 1 opposite)) (stopAt target index))) ≤
      startLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index winning direction opposite qRead (fun _ => true) :=
  start_hopAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning direction opposite qRead (fun _ => true) correct respects

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.start_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.start_hop
