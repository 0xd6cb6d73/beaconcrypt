-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCurrentRun
/-! The original Current begin branch performs its own repeated view/replay check and enters the literal fresh reference client only from the actual masked state. Empty consumed IDs are a local actual-store fact; replay absence, control selection and supported token allocation are derived internally without a whole-method success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- The literal Current replay gate derives absence from its own actual empty consumed list and retains the reached mask. -/
theorem current_begin_run_empty {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type}
    {base : OracleSpec I} [AdapterSealPrimitive.Operations]
    (cfg : Runtime n source P KemSK E base) (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (authenticated : registration.AuthenticatedInit) (before : List (Option Handle) × StateH n source P KemSK)
    (empty : before.2.1.1.server.consumed = []) :
    currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated) before =
      referenceClientRun cfg cfg.reserveRegistration exposed index world stop before.2.1.1.server.control authenticated (observedMask before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, current_bind_run, current_view_run, pure_bind]
  simp only [empty, List.contains_nil, Bool.false_eq_true, ite_false]
  exact current_reference_run cfg exposed index world stop _ _ _

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual configured Current begin derives supported allocation with the same full pin, control and completed binding from its own replay check. -/
theorem control_current_begin_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (authenticated : registration.AuthenticatedInit) (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (currentRun cfg exposed index world stop (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated) before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧ after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨ready, after, member, fields⟩ := control_reference_supported initial prepared cfg.reserveRegistration exposed index
    world stop before.2.1.1.server.control authenticated (observedMask before) empty
  refine ⟨ready, after, ?_, fields⟩
  rw [current_begin_run_empty cfg exposed index world stop authenticated before empty]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_begin_run_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.current_begin_run_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_begin_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_current_begin_supported
