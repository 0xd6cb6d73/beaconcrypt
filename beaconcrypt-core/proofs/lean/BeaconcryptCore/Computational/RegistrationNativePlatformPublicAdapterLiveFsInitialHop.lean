-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHopSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! Exact initial join and stop are followed by the original INIT reduction and both prescribed first-cell hops. One physical startup and one preparation average the three original losses, with failed startup false and zero loss. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type}
variable {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsInitialJoin (initialHandleGame initialHandleGameAt initial_join initial_stop_step)
open RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- Nonnegative losses are averaged once over the exact original sample. -/
noncomputable def initialMeanLoss {A : Type} (prior : ProbComp A) (error : A → ENNReal) : ENNReal :=
  ∑' value, Pr{let sampled ← prior}[sampled = value] * error value

/-- The unchanged INIT and two prescribed directional first-cell losses compare this same initial client. -/
theorem initial_conditional_hop (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (guess : Value → Bool) (winning : Bool)
    (full : PqxdhFullSecretInputKdf.SourceFullCorrect cfg.setup.source cfg.setup.hmac)
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    ENNReal.ofReal ((CellService.game cfg.setup.source (CellService.production cfg.setup.source) CellService.coins
      (initialWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1)).boolDistance
    (CellService.game cfg.setup.source (CellService.cells (fun _ => 1)) CellService.coins
      (initialWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1))) ≤
    initialInitLoss cfg target bit index previous ready adversary guess winning qRead +
      ENNReal.ofReal (initialStartLoss cfg target bit index previous ready adversary guess winning .serverToBeacon 0 qRead) +
      ENNReal.ofReal (initialStartLoss cfg target bit index previous ready adversary guess winning .beaconToServer 1 qRead) := by
  have initialized := initial_init_hop cfg target bit index previous ready adversary guess winning full qRead bounded
  have first := ENNReal.ofReal_le_ofReal
    (initial_start_hop cfg target bit index previous ready adversary guess winning .serverToBeacon 0 full qRead bounded)
  rw [initial_counts_zero, initial_cells_zero] at first
  have second := ENNReal.ofReal_le_ofReal
    (initial_start_hop cfg target bit index previous ready adversary guess winning .beaconToServer 1 full qRead bounded)
  rw [← initial_counts_middle, initial_counts_one] at second
  exact boolDistance_of_close _ _ _
    (((close_of_boolDistance _ _ _ initialized).trans
      (close_of_boolDistance _ _ _ first)).trans (close_of_boolDistance _ _ _ second))

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag (initialRootPart)
variable {Error : Type}
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterServerConstructorPrimitive.Standard]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
    (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)

/-- The prescribed initial endpoint has exactly one eager cell in each direction and the original stop. -/
noncomputable def initialCellPart {n : Nat}
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
      (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (budget : PqxdhDeploymentInterface.Budget)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
        (source := source) (KemSK := KemSK)) Value)
    (guess : RegistrationNativeExperiment.Public → Value → Bool) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGame (n := n) (P := P) (KemSK := KemSK) (E := E) (I := I) (R := R) (Error := Error) (Value := Value) (base := base) (source := source) (setup := setup) (checks := checks) configuration budget adversary guess identityIndex identifier rng previous
    target bit index winning (CellService.cells (fun _ => 1)) (stopAt target index)

/-- One common physical-startup and preparation average of the original INIT and both first-cell losses. -/
noncomputable def initialCellLoss {n : Nat}
    (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
      (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
    (budget : PqxdhDeploymentInterface.Budget)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
        (source := source) (KemSK := KemSK)) Value)
    (guess : RegistrationNativeExperiment.Public → Value → Bool) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool) (qRead : Nat) : ENNReal :=
  initialMeanLoss (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng) (fun packet =>
    match packet.val.1.ready with
    | none => 0
    | some ready => initialMeanLoss
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2)
      (fun prepared =>
        let cfg := sourceRuntime (n := n) (P := P) (E := E) (R := R) (Error := Error) configuration ready.initial.created ready.initial.credential target prepared
        initialInitLoss cfg target bit index previous ready adversary (guess ready.initial.public) winning qRead +
          ENNReal.ofReal (initialStartLoss cfg target bit index previous ready adversary (guess ready.initial.public) winning .serverToBeacon 0 qRead) +
          ENNReal.ofReal (initialStartLoss cfg target bit index previous ready adversary (guess ready.initial.public) winning .beaconToServer 1 qRead)))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal original startup averages the three conditional losses exactly once. -/
theorem initial_stopped_cell_hop (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)
    (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    ENNReal.ofReal ((initialHandleGame (n := n) (P := P) (KemSK := KemSK) (E := E) (I := I) (R := R) (Error := Error) (Value := Value) (base := base) (source := source) (setup := setup) (checks := checks) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning (CellService.production setup.source) (stopAt target index)).boolDistance
    (initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning)) ≤
      initialCellLoss (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning qRead := by
  unfold initialCellPart initialHandleGame initialHandleGameAt initialCellLoss initialMeanLoss
  apply distance_of_average
  intro packet _supported
  cases returned : packet.val.1.ready with
  | none => simp only [ProbComp.boolDistance_self, ENNReal.ofReal_zero, le_refl]
  | some ready =>
    apply distance_of_average
    intro prepared _prepared
    simpa only [Bool.and_true, initialWork, sourceRuntime] using initial_conditional_hop
      (sourceRuntime (n := n) (P := P) (E := E) (R := R) (Error := Error) configuration ready.initial.created ready.initial.credential target prepared)
      target bit index previous ready adversary (guess ready.initial.public) winning full qRead bounded

variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))

include objects serverEd in
omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original initial root part reaches one eager cell per direction with exactly the three startup-averaged losses. -/
theorem initial_cell_hop (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)
    (full : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac) (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    ENNReal.ofReal ((initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning).boolDistance
    (initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning)) ≤
      initialCellLoss (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning qRead := by
  have same := (initial_join (n := n) configuration budget adversary guess objects ensureInit serverEd
    (previous := previous) (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
    (target := target) (bit := bit) (index := index) (winning := winning)).trans
    (initial_stop_step (n := n) configuration budget adversary guess
      (previous := previous) (identityIndex := identityIndex) (identifier := identifier) (rng := rng)
      (target := target) (bit := bit) (index := index) (winning := winning))
  simp only [prEvent_eq_evalDist_singleton] at same
  have distance : (initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning).boolDistance
    (initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning) =
    (initialHandleGame (n := n) (P := P) (KemSK := KemSK) (E := E) (I := I) (R := R) (Error := Error) (Value := Value) (base := base) (source := source) (setup := setup) (checks := checks) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning (CellService.production setup.source) (stopAt target index)).boolDistance
    (initialCellPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning) := by
    unfold ProbComp.boolDistance
    rw [same]
  rw [distance]
  exact initial_stopped_cell_hop (n := n) (configuration := configuration) (budget := budget)
    (adversary := adversary) (guess := guess) (identityIndex := identityIndex) (identifier := identifier)
    (rng := rng) (previous := previous) (target := target) (bit := bit) (index := index)
    (winning := winning) full qRead bounded

#guard_full_output_values initialMeanLoss includes [tsum]
#guard_full_output_values initial_conditional_hop includes [initial_init_hop, initial_start_hop]
#guard_full_output_values initialCellPart includes [initialHandleGame]
#guard_full_output_values initialCellLoss includes [initialMeanLoss, initialInitLoss, initialStartLoss]
#guard_full_output_values initial_stopped_cell_hop includes [initial_conditional_hop, distance_of_average]
#guard_full_output_values initial_cell_hop includes [initial_join, initial_stop_step, initial_stopped_cell_hop]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialMeanLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialMeanLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_conditional_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_conditional_hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCellPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCellPart
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCellLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCellLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_stopped_cell_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_stopped_cell_hop
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_cell_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_cell_hop
