-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessGames
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! The literal physical startup and same one KEM preparation average the conditional six-term first-cell loss. Failed startup retains its original false result and contributes zero. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- The original probability-weighted average of a conditional numeric loss. -/
noncomputable def meanLoss {A : Type} (prior : ProbComp A) (error : A → ENNReal) : ENNReal :=
  ∑' value, Pr{let sampled ← prior}[sampled = value] * error value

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


/-- The six-term core loss averaged over the literal common physical startup and same Prepared draw. -/
noncomputable def startLoss (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (direction : Direction) (opposite qRead : Nat)
    (selector : HPoint n source P KemSK Value → Bool) : ENNReal :=
  meanLoss (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng) (fun packet =>
    match packet.val.1.ready with
    | none => 0
    | some ready => meanLoss
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
      (fun prepared => ENNReal.ofReal (clientLoss
        (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
        target index bounds previous ready adversary direction opposite qRead filter guess winning selector)))

/-- The literal source startup preserves the first-cell hop, with the same six terms averaged on its actual branches. -/
theorem start_hopAt (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (direction : Direction) (opposite qRead : Nat)
    (selector : HPoint n source P KemSK Value → Bool)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects
      .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning (CellService.cells (counts direction 0 opposite)) (stopAt target index) selector).boolDistance
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning (CellService.cells (counts direction 1 opposite)) (stopAt target index) selector)) ≤
      startLoss configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index winning direction opposite qRead selector := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGameAt startLoss meanLoss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro packet _supported
  cases returned : packet.val.1.ready with
  | none => simp only [ProbComp.boolDistance_self, ENNReal.ofReal_zero, le_refl]
  | some ready =>
      apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
      intro prepared _prepared
      exact ENNReal.ofReal_le_ofReal (client_hop
        (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
        target index bounds previous ready adversary correct direction opposite qRead respects
        filter guess winning selector)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.meanLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.meanLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.startLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.startLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.start_hopAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.start_hopAt
