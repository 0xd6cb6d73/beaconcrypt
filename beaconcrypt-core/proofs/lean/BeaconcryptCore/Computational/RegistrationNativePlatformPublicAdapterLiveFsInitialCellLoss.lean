-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCellStartup
/-! The initial-cell loss is exactly one common startup average of one INIT loss and two directional first-cell losses. Linearity relates that literal expression to the already averaged imported first-cell bounds without counting startup twice. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (meanLoss)

/-- Numeric averaging distributes over a sum of nonnegative conditional losses. -/
theorem meanLoss_add {A : Type} (prior : ProbComp A) (first second : A → ENNReal) :
    meanLoss prior (fun value => first value + second value) = meanLoss prior first + meanLoss prior second := by
  simp only [meanLoss, mul_add, ENNReal.tsum_add]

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




/-- The prescribed initial endpoint has one eager cell in each direction at the same constant-one stop. -/
noncomputable def initialPart (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.handleGame (n := n)
    configuration identityIndex identifier rng bounds adversary budget filter guess previous
    target index winning (CellService.cells (fun _ => 1)) (stopAt target index)

/-- Exactly one common startup average of the one INIT core and both conditional first-cell losses. -/
noncomputable def initialLoss (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (qRead : Nat) : ENNReal :=
  meanLoss (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng) (fun packet =>
    match packet.val.1.ready with
    | none => 0
    | some ready => meanLoss
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
      (fun prepared =>
        let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
        initClientLoss cfg target index bounds previous ready adversary qRead filter guess winning (fun _ => true) +
          ENNReal.ofReal (RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientLoss cfg target index
            bounds previous ready adversary .serverToBeacon 0 qRead filter guess winning (fun _ => true)) +
          ENNReal.ofReal (RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientLoss cfg target index
            bounds previous ready adversary .beaconToServer 1 qRead filter guess winning (fun _ => true))))

/-- The literal common mean equals the one averaged INIT loss plus each already averaged directional first-cell loss once. -/
theorem initialLoss_sum (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (qRead : Nat) :
    initialLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning qRead =
      initLossAt (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning qRead (fun _ => true) +
      RegistrationNativePlatformPublicAdapterLiveFsStartHop.startLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning .serverToBeacon 0 qRead (fun _ => true) +
      RegistrationNativePlatformPublicAdapterLiveFsStartHop.startLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous target index winning .beaconToServer 1 qRead (fun _ => true) := by
  unfold initialLoss initLossAt RegistrationNativePlatformPublicAdapterLiveFsStartHop.startLoss
  rw [← meanLoss_add, ← meanLoss_add]
  apply congrArg (meanLoss (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng))
  funext packet
  cases packet.val.1.ready with
  | none => simp only [zero_add]
  | some ready => simp only [meanLoss_add]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.meanLoss_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.meanLoss_add

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialPart

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialLoss_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialLoss_sum
