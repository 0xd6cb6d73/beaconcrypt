-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleEventCands
/-! The actual initial client and final keyed probe are forwarded to the generic cell core. Original initial read accounting supplies every-world candidate bounds without a caller work certificate. -/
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

/-- The original initialized initial client, followed by its same final target-material probe. -/
noncomputable def initialWork (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value) :=
  CellService.targetProbe tposI (initialClient cfg index.val target bit previous ready adversary)

/-- Exact forwarding to the original INIT specification retains the probe and complete reached initial state. -/
noncomputable def initialCoreWork (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value) :=
  simulateQ CellService.toCore (initialWork cfg target bit index previous ready adversary)

/-- The actual initial read allowance supplies the original core candidate cap in every world. -/
theorem initial_core_bounded (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    ∀ world point, point ∈ support (simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.impl cfg.setup.source world
        (stopAt target index) + CellService.coins)
      (initialCoreWork cfg target bit index previous ready adversary)) →
      (candsI point.1).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead :=
  CellService.targetProbe_core_bounded cfg.setup.source (stopAt target index)
    ⟨.serverToBeacon, Nat.one_ne_zero⟩ CellService.coins tposI
    (initialClient cfg index.val target bit previous ready adversary) candsI
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (fun world point supported => initial_cands_bound cfg index.val target bit previous ready adversary
      qRead (bounded ready.initial.public) world (stopAt target index) point supported)

#guard_full_output_values initialWork includes [initialClient, CellService.targetProbe]
#guard_full_output_values initialCoreWork includes [initialWork, CellService.toCore]
#guard_full_output_values initial_core_bounded includes [initial_cands_bound, CellService.targetProbe_core_bounded]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCoreWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialCoreWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_core_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_core_bounded
