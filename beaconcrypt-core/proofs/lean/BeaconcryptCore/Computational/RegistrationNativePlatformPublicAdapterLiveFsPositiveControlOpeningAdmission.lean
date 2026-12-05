-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlOpeningAead
/-! The original initial-record plaintext gate checks the retained sender and every assigned-key-ID prefix byte before publishing the exact kernel and application suffix. These local admission laws do not infer commitment or whole-client success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationInputs RegistrationPublication PqxdhRefinement

/-- Original initial-record admission accepts exactly the retained sender, complete LE64 assignment prefix and nonempty application, keeping the actual kernel. -/
theorem after_open_plaintext_admitted {K : Type}
    (agreement : agreement.BeaconAgreement) (kernel : K)
    (opened : record.OpenedRecord (Slice U8))
    (nonempty : 8 < opened.plaintext.val.length)
    (sender : opened.key_id = agreement.candidate.server_binding.identity_key_id)
    (bytes : (opened.plaintext.val.take 8).map PqxdhRefinement.absByte =
      Pqxdh.LE64 agreement.candidate.assigned_key_id.val) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement
      ⟨agreement.candidate.server_binding.identity_key_id⟩ kernel (.Some opened) =
      .ok (.Ok ⟨⟨agreement.candidate.server_binding, agreement.candidate.assigned_key_id⟩,
        completedBinding agreement.binding agreement.candidate.assigned_key_id,
        kernel, opened.plaintext.drop 8#usize⟩) := by
  obtain ⟨expected, expectedRun, expectedBytes⟩ := registration_key_id_binding_abs agreement.candidate.assigned_key_id
  let boundPart : Slice U8 := ⟨opened.plaintext.val.take 8, by
    have size := opened.plaintext.property
    simp only [List.length_take]
    omega⟩
  let applicationPart := opened.plaintext.drop 8#usize
  have splitRun : core.slice.Slice.split_at opened.plaintext pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE =
      .ok (boundPart, applicationPart) := by
    simp [core.slice.Slice.split_at, rust_primitives.slice.slice_split_at,
      Aeneas.Std.core.slice.Slice.split_at, pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE,
      Slice.length, Nat.le_of_lt nonempty, List.splitAt_eq, boundPart, applicationPart, Slice.drop]
  obtain ⟨converted, convertedRun, convertedFacts⟩ := copied_slice_exact 8#usize boundPart
  cases converted with
  | Err error =>
    exact False.elim (convertedFacts (by
      simp [boundPart, List.length_take, Nat.min_eq_left (Nat.le_of_lt nonempty)]))
  | Ok bound =>
    have boundBytes : PqxdhRefinement.absBytes bound = (opened.plaintext.val.take 8).map PqxdhRefinement.absByte := by
      simp [PqxdhRefinement.absBytes, convertedFacts.1, boundPart]
    have longEnough : pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE.val < opened.plaintext.val.length := by
      simpa [pqxdh.REGISTRATION_KEY_ID_BINDING_SIZE] using nonempty
    simp [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen,
      core.slice.Slice.len, rust_primitives.slice.slice_length, Nat.not_le.mpr longEnough,
      splitRun, convertedRun, pqxdh.authenticate_registration_key_id_binding,
      pqxdh.BeaconRegistrationCandidate.key_id_binding, expectedRun, array_eq_abs,
      boundBytes, expectedBytes, sender, bytes, pqxdh.AuthenticatedBeaconRegistration.assigned_key_id,
      session.CompletedRegistrationBinding.finish, pqxdh.beacon_commit, completedBinding, applicationPart]

/-- The original first receive issues the exact retained material, combined ciphertext and associated data, with no source or chain-byte premise. -/
theorem first_open_aead_request {Send Receive : Type}
    (send : Send) (receive next : Receive) (material : ratchet.RatchetMaterial)
    (context : record.OpenFrameContext) (agreement : agreement.BeaconAgreement) :
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.native
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused) agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context)).request =
      .ok (.Some ⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩) := by
  rfl

/-- The actual first receive consumes its target material and publishes the original sequence-one receive kernel, with no cached slot or chain reconstruction. -/
theorem first_open_kernel_finish {Send Receive : Type}
    (send : Send) (receive next : Receive) (material : ratchet.RatchetMaterial)
    (context : record.OpenFrameContext) (plaintext : Slice U8) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) (.Some plaintext) =
      .ok (PqxdhServerAuthBeaconFirstOpening.published send next,
        .Some (⟨plaintext, context.sender_kid, 1#u64⟩ : record.OpenedRecord (Slice U8))) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish
  rw [show RawCtxInterpretedOpening.sequence
    (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) = .ok 1#u64 from rfl]
  simp only [bind_tc_ok]
  rw [RawCtxChainReceive.normalFinish_exact, PqxdhServerAuthBeaconFirstOpening.finish_one]
  rfl

/-- The original first-record finish admits the exact sequence-one plaintext and retains its published opaque kernel and authenticated application suffix. -/
theorem first_open_finish_admitted {Send Receive : Type}
    (send : Send) (receive next : Receive) (material : ratchet.RatchetMaterial)
    (context : record.OpenFrameContext) (agreement : agreement.BeaconAgreement) (plaintext : Slice U8)
    (nonempty : 8 < plaintext.val.length)
    (sender : context.sender_kid = agreement.candidate.server_binding.identity_key_id)
    (bytes : (plaintext.val.take 8).map PqxdhRefinement.absByte =
      Pqxdh.LE64 agreement.candidate.assigned_key_id.val) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) (.Some plaintext) =
      .ok (.Ok ⟨⟨agreement.candidate.server_binding, agreement.candidate.assigned_key_id⟩,
        completedBinding agreement.binding agreement.candidate.assigned_key_id,
        PqxdhServerAuthBeaconFirstOpening.published send next, plaintext.drop 8#usize⟩) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish
  simp only [pqxdh.BeaconRegistrationCandidate.server_key_id, pqxdh.BeaconAborted.new, bind_tc_ok]
  rw [first_open_kernel_finish]
  simp only [bind_tc_ok]
  exact after_open_plaintext_admitted agreement _ ⟨plaintext, context.sender_kid, 1#u64⟩ nonempty sender bytes

/-- The actual configured first AEAD continuation admits its real body/header and publishes the same original kernel/application, with its one entered marker and complete reached states. -/
theorem control_first_aead_program_admitted {Send Receive : Type} {n : Nat}
    {source : RegistrationNativeMldsa.Source} {P : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512) (sharedTag : PqxdhSecretInputKdf.RootOutput)
    (wire : RegistrationNativeWire.Wire)
    (send : Send) (receive next : Receive) (material : ratchet.RatchetMaterial)
    (context : record.OpenFrameContext) (agreement : agreement.BeaconAgreement) (plaintext : Slice U8)
    (nonempty : 8 < plaintext.val.length)
    (sender : context.sender_kid = agreement.candidate.server_binding.identity_key_id)
    (bytes : (plaintext.val.take 8).map PqxdhRefinement.absByte =
      Pqxdh.LE64 agreement.candidate.assigned_key_id.val)
    (combined : context.base_ciphertext.val = plaintext.val ++ context.tag.val)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P Unit) :
    let request : record.AeadRequest := ⟨material.key.bytes, material.nonce.bytes, context.base_ciphertext, context.associated_data⟩
    ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.beaconRecordsH
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup sharedTag hmac) wire)
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.program agreement
        (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context))).run owners).run
          environment).run before) =
      pure (((.ok (.Ok ⟨⟨agreement.candidate.server_binding, agreement.candidate.assigned_key_id⟩,
        completedBinding agreement.binding agreement.candidate.assigned_key_id,
        PqxdhServerAuthBeaconFirstOpening.published send next, plaintext.drop 8#usize⟩), owners),
        {environment with recordRequests := environment.recordRequests ++
          [RegistrationWorldAgreement.recordCall (.openAead request)]}), before) := by
  dsimp only
  rw [control_beacon_aead_program_run hmac sharedTag wire agreement _ _ plaintext context.tag
    (first_open_aead_request send receive next material context agreement) combined]
  rw [first_open_finish_admitted send receive next material context agreement plaintext nonempty sender bytes]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.after_open_plaintext_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.after_open_plaintext_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_open_aead_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_open_aead_request

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_open_kernel_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_open_kernel_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_open_finish_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.first_open_finish_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_aead_program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_first_aead_program_admitted
