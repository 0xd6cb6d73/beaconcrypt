-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPrefixDrive
/-! Literal fresh Server admission initializes the original agreement state and the same nine-fuel Word driver. Actual supported completion follows from internally proved callback laws, retaining the authenticated binding and complete reached state without a supplied admission or whole-driver success certificate. -/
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

/-- Original agreement-state initialization succeeds and retains its exact input. -/
theorem original_agreement_state (input : agreement.AgreementInput) :
    ∃ state, agreement.AgreementState.new input = .ok state ∧ state.input = input := by
  simp only [agreement.AgreementState.new, ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok]
  exact ⟨_, rfl, rfl⟩

/-- Actual configured fresh Server entry has a supported completion with the same authenticated binding. -/
theorem control_entry_supported {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (server : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (before : List (Option Handle) × StateH n control Unit Unit) :
    let cfg := controlRuntime initial prepared
    ∃ word ready after, (.ok (.completed word (.server ready)), after) ∈ support
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated)).run before)) ∧
      ready.agreement.binding = authenticated.binding := by
  dsimp only
  let cfg := controlRuntime initial prepared
  obtain ⟨state, created, retained⟩ := original_agreement_state
    (.Server server .Fresh authenticated.registration authenticated.binding)
  have admitted := (KeyAgreement.server_entry_refines server authenticated).2
  rw [created, Aeneas.Std.bind_tc_ok] at admitted
  have entry : RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server server .Fresh authenticated =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive 9 ⟨.GenerateEphemeral ⟨state⟩, RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial⟩ := by
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server, admitted, RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission]
  obtain ⟨word, ready, after, member, bound⟩ := control_server_drive initial prepared exposed index world stop state
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial server authenticated.registration authenticated.binding
    retained before
  refine ⟨word, ready, after, ?_, bound⟩
  rw [entry]
  exact member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.original_agreement_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.original_agreement_state

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_entry_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_entry_supported
