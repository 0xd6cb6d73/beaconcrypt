-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlDriveRun
/-! The original fourth Server DH continuation enters an admitted root request when the retained four original DH contributions are nonzero. The configured actual fourth callback discharges its own new nonzero contribution internally and retains the complete reached state; the three earlier contributions are local phase facts to derive from the preceding actual steps. -/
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
attribute [local irreducible] agreement.finish_dh

/-- The literal fourth DH resume admits the exact original Server candidate without a root-value condition. -/
theorem server_fourth_admitted (state : agreement.AgreementState) (server : pqxdh.ServerState)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (first : PqxdhRefinement.absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : PqxdhRefinement.absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : PqxdhRefinement.absBytes state.dh3.bytes ≠ Pqxdh.zero32)
    (fourth : Array U8 32#usize) (last : PqxdhRefinement.absBytes fourth ≠ Pqxdh.zero32) :
    ∃ candidate : pqxdh.PendingServerRegistration,
      (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).resume (.Some fourth) =
        .ok (.RootKdf ⟨.Server candidate binding⟩) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩) ∧
      candidate.server_binding = binding.server_pin.binding := by
  let updated : agreement.AgreementState := {RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero with dh4 := ⟨fourth⟩}
  have nonzero : Pqxdh.dhNonZero (PqxdhRefinement.absDHs (KeyAgreement.stateSecrets updated)) :=
    ⟨first, second, third, last⟩
  obtain ⟨candidate, resumed, admitted, bound⟩ := server_root_admission updated server registration binding nonzero
  have kept : {updated with input := .Server server .Fresh registration binding} = updated := by
    rw [← input]
    rfl
  have finished := (congrArg agreement.finish_dh kept).symm.trans resumed
  refine ⟨candidate, ?_, admitted, bound⟩
  simpa only [agreement.DhPending.resume, ratchet.RatchetChain.from_bytes, Aeneas.Std.bind_tc_ok] using finished
/-- The actual configured fourth DH step reaches the admitted original RootKdf phase using its internally derived nonzero reply. -/
theorem control_fourth_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server .Fresh registration binding)
    (first : PqxdhRefinement.absBytes state.dh1.bytes ≠ Pqxdh.zero32)
    (second : PqxdhRefinement.absBytes state.dh2.bytes ≠ Pqxdh.zero32)
    (third : PqxdhRefinement.absBytes state.dh3.bytes ≠ Pqxdh.zero32)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, .Fourth⟩, word⟩ before) →
    ∃ candidate : pqxdh.PendingServerRegistration,
      result.1 = .ok ⟨.RootKdf ⟨.Server candidate binding⟩, word⟩ ∧
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
        (RegistrationNativePlatformPublicAdapterArchivalRootReference.request ⟨.Server candidate binding⟩) ∧
      candidate.server_binding = binding.server_pin.binding ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧ result.2.1 = before.1 := by
  dsimp only
  intro supported
  have facts := control_dh_step initial prepared exposed index world stop state word server .Fresh registration binding
    input scalar .Fourth before stored result supported
  change result.1 = RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, .Fourth⟩ : agreement.DhPending).resume
      (.Some (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
        scalar registration.beacon_one_time_public_key))) ∧ _ at facts
  obtain ⟨candidate, resumed, admitted, bound⟩ := server_fourth_admitted state server registration binding input
    first second third _ (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _)
  exact ⟨candidate, facts.1.trans (congrArg (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word) resumed), admitted, bound, facts.2⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_fourth_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_fourth_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_fourth_step
