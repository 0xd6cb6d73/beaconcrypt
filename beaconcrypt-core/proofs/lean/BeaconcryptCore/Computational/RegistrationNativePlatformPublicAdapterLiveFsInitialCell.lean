-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellLoss
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
/-! One unchanged INIT hop and the two prescribed directional first-cell hops establish the initial-cell field. Exact join and stop probability transport retains the original source endpoint without an additional loss. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsRootSplit (pinnedPart pinnedReady rootPart root_pin_true)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (handleGame handleGameAt eventB)
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)


open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)

open RegistrationNativePlatformPublicAdapterLiveFsStartHop (counts)

/-- The prescribed three cryptographic hops compare stopped production to one eager cell in each direction. -/
theorem stopped_initial_hop (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (qRead : Nat)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects
      .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning (CellService.production setup.source) (stopAt target index)).boolDistance
      (initialPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning)) ≤
      initialLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning qRead := by
  rw [initialLoss_sum]
  unfold initialPart
  have initialized := init_hopAt (n := n) configuration identityIndex identifier rng bounds adversary budget
    filter guess previous target index winning qRead (fun _ => true) correct respects
  have first := RegistrationNativePlatformPublicAdapterLiveFsStartHop.start_hop (n := n)
    configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning .serverToBeacon 0 qRead correct respects
  rw [counts_zero, cells_zero] at first
  have second := RegistrationNativePlatformPublicAdapterLiveFsStartHop.start_hop (n := n)
    configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning .beaconToServer 1 qRead correct respects
  rw [← counts_middle, counts_one] at second
  exact RegistrationNativePlatformPublicAdapterHybridArithmetic.boolDistance_of_close _ _ _
    (((RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ initialized).trans
      (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ first)).trans
      (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ second))

include objects ensureInit serverEd in
/-- The actual original finite root part reaches the prescribed initial cell world with exactly the once-averaged INIT and two first-cell losses. -/
theorem initial_hop (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (qRead : Nat)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects
      .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning).boolDistance
      (initialPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning)) ≤
      initialLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning qRead := by
  rw [root_distance (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds
    adversary budget filter guess previous target index winning]
  exact stopped_initial_hop (n := n) configuration identityIndex identifier rng bounds adversary budget
    filter guess previous target index winning qRead correct respects

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.stopped_initial_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.stopped_initial_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initial_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initial_hop
