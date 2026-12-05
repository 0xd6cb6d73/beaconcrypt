-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinGame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagPhysicalPin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoinProduction
/-! The initial handle game uses the literal original physical startup, its own Ready and one original preparation. The same initial client and full keyed probe are retained without an external root draw. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag (initialPinnedReady initialPinnedPart initialRootPart initial_root_pin_true)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (initializedRuntime)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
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
variable (budget : PqxdhDeploymentInterface.Budget)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "Point" => IPoint n source P KemSK Value

/-- Original startup None rejects, while its own Ready selects one preparation and the same probed initial client. -/
noncomputable def initialHandleGameAt (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp World) (stop : Direction → Nat) (selector : Point → Bool) :
    ProbComp Bool := do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure false
  | some ready =>
    let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
    let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
    CellService.game setup.source sample CellService.coins
      (CellService.targetProbe tposI (initialClient cfg index.val target bit previous ready adversary)) stop
      (CellService.okTarget
        (fun point => okI setup.source canonical budget target winning (guess ready.initial.public) bit point &&
          selector point) candsI)
      (fun direction probed => spanI direction probed.1) (fun probed => candsI probed.1)

/-- The original full initial handle event uses the always-true selector. -/
noncomputable def initialHandleGame (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (winning : Bool) (sample : ProbComp World) (stop : Direction → Nat) : ProbComp Bool :=
  initialHandleGameAt (n := n) configuration budget adversary guess identityIndex identifier rng previous
    target bit index winning sample stop (fun _ => true)

variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
include objects serverEd

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The same physical Ready and original preparation join the pinned byte event to one production-owned root sample. -/
theorem initial_ready_join (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : Ready) (returned : packet.val.1.ready = some ready)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    initialPinnedReady configuration budget adversary guess previous ready target bit index winning =
    (do
      let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2
      let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
      CellService.game setup.source (CellService.production setup.source) CellService.coins
        (CellService.targetProbe tposI (initialClient cfg index.val target bit previous ready adversary)) (fun _ => 0)
        (CellService.okTarget (okI setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
        (fun direction probed => spanI direction probed.1) (fun probed => candsI probed.1)) := by
  unfold initialPinnedReady
  refine congrArg (fun continuation : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK → ProbComp Bool =>
    RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2 >>= continuation) ?_
  funext prepared
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  let entered := initializedRuntime cfg ready.initial
  let before := coldInitialO (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)
  let work := adversary ready.initial.public
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellJoin.production_probe]
  have joined := initial_provenance_game_erased entered canonical target winning (guess ready.initial.public) bit
    (budget.accept + budget.finish) index ($ᵗ RootOutput) work before
    (coldInitialO_inv entered.setup.hmac index.val _)
  calc
    _ = (($ᵗ RootOutput) >>= fun root => eventBI entered canonical target winning (guess ready.initial.public) bit
        (budget.accept + budget.finish) index <$>
      (simulateQ (initialTaggedClientB entered index.val target bit root) work).run
        (projectInitialO entered root before)) := by
      refine congrArg (fun continuation : RootOutput → ProbComp Bool => ($ᵗ RootOutput) >>= continuation) ?_
      funext root
      have sourceRun := initial_source_provenance (n := n) (configuration := configuration)
        (target := target) (prepared := prepared) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
        previous identityIndex identifier rng packet ready returned index.val root bit adversary
      have coldRun := initial_cold_byte entered index.val target bit root work
        (RegistrationNativeKemServerState.project ready.initial.state, previous)
      dsimp only [RegistrationNativePlatformPublicAdapterLiveFsRootSplit.initialTagged] at sourceRun
      rw [sourceRun.symm.trans coldRun]
      rfl
    _ = _ := joined

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Literal startup keeps its original None branch and its own Ready in the exact pinned-to-handle game. -/
theorem initial_pinned_startup (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    initialPinnedPart (n := n) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning =
    initialHandleGame (n := n) configuration budget adversary guess identityIndex identifier rng previous
      target bit index winning (CellService.production setup.source) (fun _ => 0) := by
  unfold initialPinnedPart initialHandleGame initialHandleGameAt
  refine congrArg (fun continuation :
      {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
        setup configuration.generator configuration.view previous identityIndex identifier rng)} → ProbComp Bool =>
    RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng >>= continuation) ?_
  funext packet
  cases returned : packet.val.1.ready with
  | none => rfl
  | some ready =>
    dsimp only
    simpa only [Bool.and_true] using initial_ready_join (n := n) (configuration := configuration) (budget := budget)
      (adversary := adversary) (guess := guess) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
      previous identityIndex identifier rng packet ready returned target bit index winning

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The original indexed initial game and the full keyed production handle game have exactly the same true mass. -/
theorem initial_join (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool) :
    Pr{let value ← initialRootPart (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning}[value = true] =
    Pr{let value ← initialHandleGame (n := n) configuration budget adversary guess identityIndex identifier rng previous target bit index winning (CellService.production setup.source) (fun _ => 0)}[value = true] := by
  rw [initial_root_pin_true (n := n) configuration budget adversary guess identityIndex identifier rng previous
    target bit index winning]
  rw [initial_pinned_startup (n := n) (configuration := configuration) (budget := budget)
    (adversary := adversary) (guess := guess) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
    identityIndex identifier rng previous target bit index winning]

#guard_full_output_values initialHandleGameAt includes [RegistrationNativePlatformPublicAdapterInitializationPhysical.sample, RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare, CellService.game, CellService.targetProbe, initialClient]
#guard_full_output_values initialHandleGame includes [initialHandleGameAt]
#guard_full_output_values initial_ready_join includes [initial_provenance_game_erased, initial_source_provenance, coldInitialO_inv, RegistrationNativePlatformPublicAdapterLiveFsCellJoin.production_probe]
#guard_full_output_values initial_pinned_startup includes [initial_ready_join]
#guard_full_output_values initial_join includes [initial_root_pin_true, initial_pinned_startup]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGameAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGameAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initialHandleGame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_ready_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_ready_join
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_pinned_startup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_pinned_startup
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_join

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
