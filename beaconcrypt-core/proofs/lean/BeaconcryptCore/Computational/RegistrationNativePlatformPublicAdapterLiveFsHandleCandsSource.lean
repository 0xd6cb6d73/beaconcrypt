-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsInterpret
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-! The actual initialized handle client records no more observations than the original public read allowance in every cell world and every stop schedule. Initialization supplies its literal empty history internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

theorem handle_history_bound (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (other : QueryImpl unifSpec ProbComp) (world : CellService.World) (stop : Direction → Nat)
    (point : Value × (StateG CellService.Handle source KemSK × StateH n source P KemSK))
    (supported : point ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + other)
      (handleClient cfg rootIndex target bounds previous ready adversary))) :
    point.2.1.history.observations.length ≤ qRead := by
  rw [handleClient, stack_base_run] at supported
  simpa only [initialClientH, List.length_nil, Nat.zero_add] using
    history_bound
      ((CellService.impl cfg.setup.source world stop + other).mapStateTBase
        (wordH (initializedRuntime cfg ready.initial) rootIndex target))
      last cfg.setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val)
      (adversary ready.initial.public) qRead (respects ready.initial.public).2
      (initialClientH, cold (RegistrationNativeKemServerState.project ready.initial.state, previous)) point supported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.handle_history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.handle_history_bound
