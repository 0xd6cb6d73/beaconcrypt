-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopZeros
/-! The exact fixed-world stop equality applies to the actual initialized source handle client. The accepted probe identity then averages those event probabilities over the supplied world sampler; it adds no root draw and retains every failure outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World impl eventK)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
local notation "CS" => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec
local notation "coinsP" => RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (world : World) (lower upper : Direction → Nat)
variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
variable (index : Fin (budget.accept + budget.finish)) (winning : Bool)
variable (selector : HPoint n source P KemSK Value → Bool)

/-- The actual cold initialized source handle client has equal keyed-event probabilities at ordered stops in every fixed world. -/
theorem client_stop_raise (ordered : ∀ direction, lower direction ≤ upper direction)
    (hspan : ∀ point, (okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt cfg.setup.source.crypto budget target index direction point) :
    Pr{let point ← (simulateQ (impl cfg.setup.source world lower + coinsP)
      (handleClient cfg rootIndex target bounds previous ready adversary))}[
      eventK cfg.setup.source world (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (spanAt cfg.setup.source.crypto budget target index) (candsAt budget target index) (tposAt cfg.setup.source.crypto budget target index) point = true] =
    Pr{let point ← (simulateQ (impl cfg.setup.source world upper + coinsP)
      (handleClient cfg rootIndex target bounds previous ready adversary))}[
      eventK cfg.setup.source world (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point)
        (spanAt cfg.setup.source.crypto budget target index) (candsAt budget target index) (tposAt cfg.setup.source.crypto budget target index) point = true] := by
  simpa only [handleClient, sourceWork, initializedRuntime] using
    source_stop_raise (initializedRuntime cfg ready.initial) rootIndex target last cfg.setup.source.crypto
      ready.initial.public.serverKeyId bounds (some target.2.val) (adversary ready.initial.public)
      initialClientH (cold (RegistrationNativeKemServerState.project ready.initial.state, previous))
      cfg.setup.source world lower upper filter guess index winning selector ordered hspan

/-- The accepted material probe preserves the same keyed stop equality for every supplied world sampler. -/
theorem client_game_raise (sample : ProbComp World) (ordered : ∀ direction, lower direction ≤ upper direction)
    (hspan : ∀ point, (okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point) = true →
      ∀ direction, upper direction ≤ spanAt cfg.setup.source.crypto budget target index direction point) :
    Pr{let result ← (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game cfg.setup.source sample coinsP
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe
        (tposAt cfg.setup.source.crypto budget target index) (handleClient cfg rootIndex target bounds previous ready adversary)) lower
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point) (candsAt budget target index))
      (fun direction probed => spanAt cfg.setup.source.crypto budget target index direction probed.1)
      (fun probed => candsAt budget target index probed.1))}[result = true] =
    Pr{let result ← (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.game cfg.setup.source sample coinsP
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe
        (tposAt cfg.setup.source.crypto budget target index) (handleClient cfg rootIndex target bounds previous ready adversary)) upper
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.okTarget
        (fun point => okAt cfg.setup.source.crypto budget filter guess target index winning point && selector point) (candsAt budget target index))
      (fun direction probed => spanAt cfg.setup.source.crypto budget target index direction probed.1)
      (fun probed => candsAt budget target index probed.1))}[result = true] := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_game,
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_game]
  apply prEvent_bind_congr
  intro selectedWorld
  simp only [prEvent_map]
  exact client_stop_raise cfg rootIndex target bounds previous ready adversary selectedWorld lower upper filter guess index winning selector ordered hspan
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_stop_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_stop_raise

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_game_raise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_game_raise
