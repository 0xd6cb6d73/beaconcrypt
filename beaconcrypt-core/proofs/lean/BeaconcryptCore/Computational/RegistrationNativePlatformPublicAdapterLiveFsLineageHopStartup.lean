-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHopMeanClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorldDefinitions
/-! The actual lineage endpoint retains literal physical startup, every failed Ready and the same one Prepared draw. The exact conditional six-term loss is averaged once over those shared source draws, after its original World-context averages. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

open RegistrationNativePlatformPublicAdapterLiveFsStartHop (meanLoss)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects depthBound)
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



attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveFsHandleWord.handleClient

/-- Literal physical startup and the same one Prepared draw precede the actual joint lineage game. -/
noncomputable def lineageGame (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (j count : Nat) (winning : Bool) : ProbComp Bool := do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure false
  | some ready => do
    let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
    let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
    clientGame cfg target index bounds previous ready adversary direction j count filter guess winning

/-- The six exact lineage-hop terms averaged once over the actual startup and one Prepared draw. -/
noncomputable def lineLoss (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (j : Nat) (winning : Bool) (qRead : Nat) : ENNReal :=
  meanLoss (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng) (fun packet =>
    match packet.val.1.ready with
    | none => 0
    | some ready => meanLoss
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
      (fun prepared => clientLoss
        (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
        target index bounds previous ready adversary direction j qRead filter guess winning))

/-- The frozen original above-depth game has exactly the same source/World/selected-lineage distribution. -/
theorem above_lineage (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (stage j : Nat) (winning : Bool) :
    EvalDistEq
      (RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above (n := n) configuration identityIndex identifier rng
        bounds adversary budget filter guess previous target index direction stage (j + 1) winning)
      (lineageGame (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
        target index direction j (stage + 1) winning) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above handleGameAt lineageGame
  apply EvalDistEq.bind_right
  intro packet
  cases returned : packet.val.1.ready with
  | none => exact EvalDistEq.rfl
  | some ready =>
    apply EvalDistEq.bind_right
    intro prepared
    have law := client_cells
      (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
      target index bounds previous ready adversary direction j (stage + 1) filter guess winning
    have sameSetup :
        (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared).setup = setup := rfl
    dsimp only [RegistrationNativePlatformPublicAdapterLiveFsStartHop.counts,
      RegistrationNativePlatformPublicAdapterLiveFsStartHop.clientWork] at law
    rw [sameSetup] at law
    exact law

/-- Literal startup and one Prepared draw average the already conditional six-term loss once. -/
theorem source_hop (target : Session budget) (index : Fin (budget.accept + budget.finish))
    (direction : Direction) (j : Nat) (winning : Bool) (qRead : Nat)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    ENNReal.ofReal ((lineageGame (n := n) configuration identityIndex identifier rng bounds adversary budget
      filter guess previous target index direction j (j + 1) winning).boolDistance
      (lineageGame (n := n) configuration identityIndex identifier rng bounds adversary budget
        filter guess previous target index direction j (j + 2) winning)) ≤
    lineLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
      target index direction j winning qRead := by
  unfold lineageGame lineLoss meanLoss
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
  intro packet _packetSupported
  cases returned : packet.val.1.ready with
  | none => simp only [ProbComp.boolDistance_self, ENNReal.ofReal_zero, le_refl]
  | some ready =>
    apply RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
    intro prepared _preparedSupported
    exact client_hop
      (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
      target index bounds previous ready adversary correct direction j qRead respects filter guess winning

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.lineageGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.lineageGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.lineLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.lineLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.above_lineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.above_lineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.source_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.source_hop
