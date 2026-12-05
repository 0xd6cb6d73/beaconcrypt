-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
/-! Exact pinning and protected-read stopping identify only the original true-event mass. This is sufficient for the Boolean distance and adds no program-equality assumption, source draw or loss. -/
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


include objects ensureInit serverEd
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)

/-- The original finite-index part has exactly the stopped production game's true-event mass. -/
theorem root_stopped_mass (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    𝒟[rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning] {true} =
    𝒟[handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning (CellService.production setup.source) (stopAt target index)] {true} := by
  have stopped := RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stop_step (n := n)
    configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
  simp only [prEvent_eq_evalDist_singleton] at stopped
  exact (RegistrationNativePlatformPublicAdapterLiveFsCellJoin.join (n := n)
    configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning).trans stopped

/-- The exact success-mass bridge preserves Boolean distance to every final game without claiming program equality. -/
theorem root_distance (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) (right : ProbComp Bool) :
    (rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning).boolDistance right =
    (handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index winning (CellService.production setup.source) (stopAt target index)).boolDistance right := by
  unfold ProbComp.boolDistance
  rw [root_stopped_mass configuration objects ensureInit serverEd identityIndex identifier rng bounds
    adversary budget filter guess previous target index winning]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.root_stopped_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.root_stopped_mass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.root_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.root_distance
