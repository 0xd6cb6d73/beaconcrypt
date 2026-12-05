-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessDefinitions
/-! The exact final candidates of the actual handle client have finite bound six times the original adaptive public-read allowance in every cell world, stop schedule and other-service interpretation. Every root-input block and repeated disclosure remains in that original list. -/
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

open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (HPoint candsAt)

/-- Every supported actual client outcome satisfies the candidate bound under the original public resource premise. -/
theorem cands_bound (cfg : Runtime n source P KemSK E base)
    {budget : PqxdhDeploymentInterface.Budget} (target : Session budget)
    (index : Fin (budget.accept + budget.finish))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : P)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value)
    (qRead : Nat) (respects : ∀ publication, LiveRespects .P budget qRead (adversary publication))
    (other : QueryImpl unifSpec ProbComp) (world : CellService.World) (stop : Direction → Nat)
    (point : HPoint n source P KemSK Value)
    (supported : point ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + other)
      (handleClient cfg index.val target bounds previous ready adversary))) :
    (candsAt budget target index point).length ≤ qCand budget qRead := by
  simp only [candsAt, List.length_map, qCand]
  have disclosed : (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] point.2.1.history).length ≤
      6 * point.2.1.history.observations.length := by
    simpa only [List.length_nil, Nat.zero_add] using known_length [] point.2.1.history
  exact disclosed.trans (Nat.mul_le_mul_left 6
    (handle_history_bound cfg index.val target bounds previous ready adversary qRead respects other world stop point supported))
#guard_full_output_values cands_bound includes [known_length, handle_history_bound]
#guard_full_output_values handle_history_bound includes [history_bound, stack_base_run]
#guard_full_output_values values_bound includes [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues_bound]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.cands_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.cands_bound
