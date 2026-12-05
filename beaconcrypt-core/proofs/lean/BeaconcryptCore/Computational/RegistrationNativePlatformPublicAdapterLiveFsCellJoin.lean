-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoinSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoinProduction
/-! Each original finite root-index part has exactly the true-event mass of the production Handle game at stop zero. The same physical startup, Ready, KEM preparation, root draw and full source carriers are retained. Pinning is used only at its distribution level. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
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
/-- The literal pinned source and production Handle game are the same complete Boolean computation. -/
theorem pinned_game (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    pinnedPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning =
      handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
        (CellService.production setup.source) (fun _ => 0) := by
  unfold pinnedPart handleGame handleGameAt
  refine bind_congr (fun packet => ?_)
  cases returned : packet.val.1.ready with
  | none => rfl
  | some ready =>
    unfold pinnedReady
    refine bind_congr (fun prepared => ?_)
    simp only [Bool.and_true]
    rw [production_probe]
    exact source_game configuration target prepared objects ensureInit serverEd bounds previous identityIndex identifier rng
      packet ready returned index filter guess winning ($ᵗ PqxdhSecretInputKdf.RootOutput) adversary
/-- The exact original finite-index true-event mass equals the actual production Handle game at stop zero. -/
theorem join (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    𝒟[rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning] {true} =
      𝒟[handleGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning
        (CellService.production setup.source) (fun _ => 0)] {true} := by
  exact (root_pin_true (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning).trans
    (congrArg (fun work : ProbComp Bool => 𝒟[work] {true})
      (pinned_game configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous
        target index winning))
#guard_full_output_values pinned_game includes [source_game, production_probe,
  RegistrationNativePlatformPublicAdapterInitializationPhysical.sample,
  RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare]
#guard_full_output_values join includes [root_pin_true, pinned_game, source_game, production_probe,
  RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.provenance_game,
  RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.source_provenance,
  RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.coldClientO_inv,
  CellService.targetProbe_game, CellService.production_ofRoot]
#guard_full_output_values join excludes [RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_split]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.pinned_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.pinned_game
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.join

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
