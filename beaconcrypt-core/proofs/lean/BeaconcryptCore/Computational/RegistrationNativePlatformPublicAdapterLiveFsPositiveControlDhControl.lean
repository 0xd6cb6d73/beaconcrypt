-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlStepControl
/-! Actual configured DH phases use the original authenticated Server operands and the scalar in the actual reached auxiliary state. Their complete supported results keep the original resume, including final root admission, and preserve every other reached H field rather than resetting the state. -/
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

private def serverRequest (state : agreement.AgreementState) (registration : pqxdh.VerifiedInitKex) :
    agreement.DhPosition → agreement.DhRequest
  | .First => ⟨.LocalIdentity, registration.beacon_prekey_public_key⟩
  | .Second => ⟨.ServerEphemeral, state.remote_identity⟩
  | .Third => ⟨.ServerEphemeral, registration.beacon_prekey_public_key⟩
  | .Fourth => ⟨.ServerEphemeral, registration.beacon_one_time_public_key⟩

private noncomputable def serverReply (seed scalar : PqxdhJointGapDh.ScalarBytes)
    (state : agreement.AgreementState) (registration : pqxdh.VerifiedInitKex)
    (position : agreement.DhPosition) : Array U8 32#usize :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dhWord
    (match position with | .First => seed | _ => scalar) (serverRequest state registration position).public_key

/-- Each actual configured ordered DH reply satisfies the original nonzero admission predicate. -/
theorem control_dh_reply_nonzero (seed scalar : PqxdhJointGapDh.ScalarBytes)
    (state : agreement.AgreementState) (registration : pqxdh.VerifiedInitKex)
    (position : agreement.DhPosition) :
    PqxdhRefinement.absBytes (serverReply seed scalar state registration position) ≠ Pqxdh.zero32 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreementSource.dh_nonzero _ _

private theorem request_eq (state : agreement.AgreementState)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server status registration binding) (position : agreement.DhPosition) :
    (⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).request =
      .ok (serverRequest state registration position) := by
  cases position <;> simp only [agreement.DhPending.request, RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem, input, serverRequest,
    pqxdh.VerifiedInitKex.impl.beacon_prekey_public_key, pqxdh.VerifiedInitKex.impl.beacon_one_time_public_key] <;> rfl

private theorem pair_of_map_pure {A S T : Type} (work : ProbComp (A × S)) (f : S → T)
    (a : A) (t : T) (mapped : Prod.map id f <$> work = pure (a, t))
    (actual : A × S) (supported : actual ∈ support work) :
    actual.1 = a ∧ f actual.2 = t := by
  have member : Prod.map id f actual ∈ support (Prod.map id f <$> work) := by
    rw [support_map]
    exact ⟨actual, supported, rfl⟩
  have same := OracleComp.eq_of_mem_support_pure _
    ((congrArg (fun w => Prod.map id f actual ∈ support w) mapped).mp member)
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- Every actual configured DH step retains the original ordered operand and actual sampled auxiliary through its complete continuation. -/
theorem control_dh_step {n : Nat}
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (exposed : Bool) (index : Nat) (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (state : agreement.AgreementState) (word : RegistrationNativeSecretWord.Word)
    (server : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (registration : pqxdh.VerifiedInitKex) (binding : session.RegistrationBinding)
    (input : state.input = .Server server status registration binding)
    (scalar : PqxdhJointGapDh.ScalarBytes) (position : agreement.DhPosition)
    (before : List (Option Handle) × StateH n control Unit Unit)
    (stored : before.2.1.1.server.world.auxiliary = ⟨some scalar⟩)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame × (List (Option Handle) × StateH n control Unit Unit)) :
    let cfg := controlRuntime initial prepared
    result ∈ support (wordStepRun cfg exposed index world stop ⟨.Dh ⟨state, position⟩, word⟩ before) →
    result.1 = RegistrationNativePlatformPublicAdapterArchivalWordAgreement.advance word ((⟨RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.setKem state RegistrationNativePlatformPublicAdapterArchivalWordAgreement.zero, position⟩ : agreement.DhPending).resume
        (.Some (serverReply initial.created.seed scalar state registration position))) ∧
      result.2.2.1.1.server.world.auxiliary = before.2.1.1.server.world.auxiliary ∧
      result.2.1 = before.1 := by
  dsimp only
  intro supported
  let cfg := controlRuntime initial prepared
  dsimp only [wordStepRun] at supported
  rw [word_dh_step state word position _ (request_eq state server status registration binding input position)] at supported
  obtain ⟨actual, member, same⟩ := mapped_old_support cfg exposed index world stop _ _ before result supported
  clear supported
  have callback : Prod.map id (fun after : StateH n control Unit Unit => after.1.1.server.world.auxiliary) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop + RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
        ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge exposed (.dh (serverRequest state registration position), word)).run before.2) =
      pure (.Some (serverReply initial.created.seed scalar state registration position), before.2.1.1.server.world.auxiliary) := by
    cases position with
    | First => exact control_old_static_dh initial prepared exposed world stop registration.beacon_prekey_public_key word before.2
    | Second => exact control_old_ephemeral_dh initial prepared exposed world stop scalar state.remote_identity word before.2 stored
    | Third => exact control_old_ephemeral_dh initial prepared exposed world stop scalar registration.beacon_prekey_public_key word before.2 stored
    | Fourth => exact control_old_ephemeral_dh initial prepared exposed world stop scalar registration.beacon_one_time_public_key word before.2 stored
  obtain ⟨reply, auxiliary⟩ := pair_of_map_pure _ _ _ _ callback actual member
  subst result
  refine ⟨?_, auxiliary, rfl⟩
  rw [reply]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_dh_reply_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_dh_reply_nonzero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_dh_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_dh_step
