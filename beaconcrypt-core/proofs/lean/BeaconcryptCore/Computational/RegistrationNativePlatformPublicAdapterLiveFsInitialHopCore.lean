-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHopWork
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellServiceCore
/-! The generic original INIT reduction is instantiated at the actual probed initial client. The full keyed decision and both lineage spans are preserved, and its every-world candidate premise is discharged internally. -/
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

/-- Original INIT loss for the same probed initial client and its full keyed initial decision. -/
noncomputable def initialInitLoss (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (guess : Value → Bool) (winning : Bool) (qRead : Nat) : ENNReal :=
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss cfg.setup.source cfg.setup.hmac
    CellService.coins (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index)
    (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
    (fun direction point => spanI direction point.1) (fun point => candsI point.1)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)

/-- The original INIT bound applies to the actual initial client, without an external candidate certificate. -/
theorem initial_init_hop (cfg : Runtime n source P KemSK E base)
    (target : Session) (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (previous : P) (ready : Ready)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Combined Value)
    (guess : Value → Bool) (winning : Bool)
    (full : PqxdhFullSecretInputKdf.SourceFullCorrect cfg.setup.source cfg.setup.hmac)
    (qRead : Nat)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.LiveRespects
      budget qRead (adversary publication)) :
    ENNReal.ofReal ((CellService.game cfg.setup.source (CellService.production cfg.setup.source)
      CellService.coins (initialWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1)).boolDistance
    (CellService.game cfg.setup.source CellService.initial
      CellService.coins (initialWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning guess bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1))) ≤
      initialInitLoss cfg target bit index previous ready adversary guess winning qRead := by
  rw [CellService.game_core cfg.setup.source _ _ _ _ ⟨.serverToBeacon, Nat.one_ne_zero⟩,
    CellService.game_core cfg.setup.source _ _ _ _ ⟨.serverToBeacon, Nat.one_ne_zero⟩]
  exact RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core cfg.setup.source cfg.setup.hmac full
    CellService.coins (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index)
    _ _ _ _ (initial_core_bounded cfg target bit index previous ready adversary qRead bounded)

#guard_full_output_values initialInitLoss includes [initialCoreWork, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss]
#guard_full_output_values initial_init_hop includes [initial_core_bounded, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.init_core]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialInitLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initialInitLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_init_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop.initial_init_hop
