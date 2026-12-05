-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHopCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopBound
/-! Both generic directional first-cell reductions use the actual initial client and full keyed event. Original initial read accounting supplies every-world candidate caps, and the constant-one stop supplies the hidden-cell condition. -/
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
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (counts)

/-- The same final probe preserves the initial candidate cap in every cell-service world. -/
theorem initial_start_bounded (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    ∀ world point, point ∈ support (simulateQ (CellService.impl cfg.setup.source world
      (stopAt target index) + CellService.coins) (initialWork cfg target bit index previous ready adversary)) →
      (candsI point.1).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead :=
  CellService.targetProbe_bounded cfg.setup.source (stopAt target index) CellService.coins tposI
    (initialClient cfg index.val target bit previous ready adversary) candsI
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (fun world point supported => initial_cands_bound cfg index.val target bit previous ready adversary
      qRead (bounded ready.initial.public) world (stopAt target index) point supported)

/-- The original directional first-cell loss at this same probed initial client. -/
noncomputable def initialStartLoss (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (guess : Value → Bool) (winning : Bool) (direction : Direction) (opposite qRead : Nat) : ℝ :=
  RegistrationNativePlatformPublicAdapterLiveFsStartHop.coreLoss cfg.setup.source cfg.setup.hmac direction
    CellService.coins (initialWork cfg target bit index previous ready adversary) (stopAt target index)
    (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
    (fun direction point => spanI direction point.1) (fun point => candsI point.1) opposite
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)

/-- Each original directional first-cell bound applies with its explicit opposite prefix length. -/
theorem initial_start_hop (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (guess : Value → Bool) (winning : Bool) (direction : Direction) (opposite : Nat)
    (full : PqxdhFullSecretInputKdf.SourceFullCorrect cfg.setup.source cfg.setup.hmac)
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    (CellService.game cfg.setup.source (CellService.cells (counts direction 0 opposite)) CellService.coins
      (initialWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1)).boolDistance
    (CellService.game cfg.setup.source (CellService.cells (counts direction 1 opposite)) CellService.coins
      (initialWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1)) ≤
      initialStartLoss cfg target bit index previous ready adversary guess winning direction opposite qRead := by
  exact RegistrationNativePlatformPublicAdapterLiveFsStartHop.cell_hop cfg.setup.source cfg.setup.hmac full
    direction CellService.coins (initialWork cfg target bit index previous ready adversary) (stopAt target index)
    Nat.zero_lt_one _ _ _ opposite _
    (initial_start_bounded cfg target bit index previous ready adversary qRead bounded)

#guard_full_output_values initial_start_bounded includes [initial_cands_bound, CellService.targetProbe_bounded]
#guard_full_output_values initialStartLoss includes [initialWork, RegistrationNativePlatformPublicAdapterLiveFsStartHop.coreLoss]
#guard_full_output_values initial_start_hop includes [initial_start_bounded, RegistrationNativePlatformPublicAdapterLiveFsStartHop.cell_hop]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_start_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_start_bounded
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialStartLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialStartLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_start_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_start_hop
