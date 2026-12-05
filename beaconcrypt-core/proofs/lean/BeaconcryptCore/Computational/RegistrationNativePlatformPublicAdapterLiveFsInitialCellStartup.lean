-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopStartup
/-! The original literal startup and same one Prepared draw average the unchanged INIT core loss. Every failed startup keeps its false result and contributes zero loss. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

open RegistrationNativePlatformPublicAdapterLiveFsStartHop (meanLoss)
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



/-- The one INIT core loss averaged once over the original common source startup. -/
noncomputable def initLossAt (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (qRead : Nat) (selector : HPoint n source P KemSK Value → Bool) : ENNReal :=
  meanLoss (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng) (fun packet =>
    match packet.val.1.ready with
    | none => 0
    | some ready => meanLoss
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
      (fun prepared => initClientLoss
        (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
        target index bounds previous ready adversary qRead filter guess winning selector))

/-- The literal common startup averages the unchanged actual INIT core exactly once. -/
theorem init_hopAt (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (qRead : Nat) (selector : HPoint n source P KemSK Value → Bool)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects
      .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning (CellService.production setup.source) (stopAt target index) selector).boolDistance
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning CellService.initial (stopAt target index) selector)) ≤
      initLossAt configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index winning qRead selector := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt initLossAt meanLoss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro packet _supported
  cases returned : packet.val.1.ready with
  | none => simp only [ProbComp.boolDistance_self, ENNReal.ofReal_zero, le_refl]
  | some ready =>
      apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
      intro prepared _prepared
      exact client_init_hop
        (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
        target index bounds previous ready adversary correct qRead respects filter guess winning selector

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initLossAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initLossAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.init_hopAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.init_hopAt
