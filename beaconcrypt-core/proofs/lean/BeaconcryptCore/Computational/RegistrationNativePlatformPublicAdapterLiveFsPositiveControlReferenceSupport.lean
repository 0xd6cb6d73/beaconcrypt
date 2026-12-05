-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlReferenceRun
/-! The actual fresh reference client derives its supported token from literal entry, the unchanged bounded driver and replay-aware retention at that driver's complete reached state. Empty consumed IDs and the current roster/pin are transported internally through the full frontend image; only the local pre-client empty-store fact remains for actual Current admission to establish. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Actual fresh reference execution derives supported current-ordinal allocation and the same completed binding from its own actual reached store. -/
theorem control_reference_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (reserve : StateT Unit ProbComp Bool) (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (empty : before.2.1.1.server.consumed = []) :
    let cfg := controlRuntime initial prepared
    ∃ ready after, (.ok (some before.2.1.1.server.sessions.length), after) ∈ support
        (referenceClientRun cfg reserve exposed index world stop server authenticated before) ∧
      after.2.1.1.server.sessions = before.2.1.1.server.sessions ++ [some ready] ∧
      ready.agreement.binding = authenticated.binding ∧
      after.2.1.1.server.pin = before.2.1.1.server.pin ∧ after.2.1.1.server.control = before.2.1.1.server.control := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨word, ready, middle, member, bound⟩ := control_entry_supported initial prepared exposed index world stop
    server authenticated before
  have frame := server_driver_interpreted_image cfg exposed index
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated) before (.ok (.completed word (.server ready)), middle) member
  have consumed := congrArg (fun image => image.consumed) frame
  have roster := congrArg (fun image => image.sessions) frame
  have pin := congrArg (fun image => image.pin) frame
  have current := congrArg (fun image => image.control) frame
  obtain ⟨after, retained, sessions, retainedPin, retainedControl⟩ := retain_empty_supported ready middle.2
    (consumed.trans empty) world stop cfg.setup.source
  refine ⟨ready, (middle.1, after), ?_, sessions.trans (congrArg (fun xs => xs ++ [some ready]) roster),
    bound, retainedPin.trans pin, retainedControl.trans current⟩
  rw [reference_client_run, mem_support_bind_iff]
  refine ⟨(.ok (.completed word (.server ready)), middle), member, ?_⟩
  rw [reference_finish_run, support_map]
  refine ⟨(.ok (some middle.2.1.1.server.sessions.length), after), retained, ?_⟩
  exact Prod.ext (congrArg (fun length => RustM.ok (some length)) (congrArg List.length roster)) rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_reference_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_reference_supported
