-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Refinement.RegistrationInbound
/-! Positive incoming Init continuation follows the literal checked Ed suffix and fixed source widths. It does not assert signature security or add a Beacon ML gate. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress
open BeaconcryptCore.Refinement
open RegistrationAuthentication RegistrationInbound RegistrationInputs RegistrationBytePrimitives

def afterCopy (before : registration.InitEd25519Verification) (opened : Slice U8) : RustM registration.InitAuthentication :=
  match before.stage with
  | .PqKey => do
      let copied ← core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from 1185#usize core.U8.Insts.CoreMarkerCopy opened
      match copied with
      | .Ok bytes => pure (.Ed25519VerificationRequested {before with stage := .PreKey, pq_key := bytes})
      | .Err _ => pure .Rejected
  | .PreKey => do
      let copied ← core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from 34#usize core.U8.Insts.CoreMarkerCopy opened
      match copied with
      | .Ok bytes => pure (.Ed25519VerificationRequested {before with stage := .OneTimeKey, pre_key := bytes})
      | .Err _ => pure .Rejected
  | .OneTimeKey => do
      let copied ← core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from 34#usize core.U8.Insts.CoreMarkerCopy opened
      match copied with
      | .Ok bytes => do
          let fields ← before.state.fields.fields
          let message ← pqxdh.InitKex.from_encoded fields.identity_key before.pre_key bytes before.pq_key
          let valid ← pqxdh.validate_init_kex message
          match valid with
          | .Ok registration =>
              let binding ← session.RegistrationBinding.new before.state.server_pin before.state.init_hash before.state.fields
              pure (.Accepted ⟨registration, binding⟩)
          | .Err _ => pure .Rejected
      | .Err _ => pure .Rejected

/-- Equal opened bytes follow the extracted stage's exact copying continuation. -/
theorem matched (before : registration.InitEd25519Verification) (opened : Slice U8)
    (matching : opened.val = (edSignedBytes before).drop 64) :
    before.resume (.Some opened) = afterCopy before opened := by
  obtain ⟨request, requestRun, _key, bytes, long⟩ := init_ed_request_exact before
  obtain ⟨suffix, suffixRun, suffixBytes⟩ := attached_suffix_exact request.signed long
  have same : opened.val = suffix.val := matching.trans (by rw [suffixBytes, bytes])
  simp only [registration.InitEd25519Verification.resume, requestRun, bind_tc_ok, suffixRun,
    core.Shared1A.Insts.CoreCmpPartialEqShared0B.ne, slice_ne_exact, same, ne_eq, not_true_eq_false,
    decide_false, Bool.false_eq_true, ite_false, afterCopy]
  cases before.stage <;> rfl

private theorem copy_array (size : Usize) (value : Std.Array U8 size) :
    core.Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError.try_from size core.U8.Insts.CoreMarkerCopy value.to_slice = .ok (.Ok value) := by
  obtain ⟨result, run, facts⟩ := copied_slice_exact size value.to_slice
  cases result with
  | Ok output =>
    have same : output = value := by apply Subtype.ext; simpa using facts.1
    simpa only [same] using run
  | Err error => exact False.elim (facts (by simpa using value.property))

/-- The exact PQ suffix reaches the real prekey verification stage. -/
theorem pq_step (before : registration.InitEd25519Verification) (value : Std.Array U8 1185#usize)
    (stage : before.stage = .PqKey) (matching : value.val = (edSignedBytes before).drop 64) :
    before.resume (.Some value.to_slice) = .ok (.Ed25519VerificationRequested {before with stage := .PreKey, pq_key := value}) := by
  rw [matched before value.to_slice matching]
  simp only [afterCopy, stage, copy_array, bind_tc_ok]
  rfl

/-- The exact prekey suffix reaches the real one-time-key stage. -/
theorem pre_step (before : registration.InitEd25519Verification) (value : Std.Array U8 34#usize)
    (stage : before.stage = .PreKey) (matching : value.val = (edSignedBytes before).drop 64) :
    before.resume (.Some value.to_slice) = .ok (.Ed25519VerificationRequested {before with stage := .OneTimeKey, pre_key := value}) := by
  rw [matched before value.to_slice matching]
  simp only [afterCopy, stage, copy_array, bind_tc_ok]
  rfl

/-- The exact final suffix and native KEX validation return the accepted Init with the original pin and request hash. -/
theorem one_step (before : registration.InitEd25519Verification) (value : Std.Array U8 34#usize)
    (stage : before.stage = .OneTimeKey) (matching : value.val = (edSignedBytes before).drop 64)
    (registration : pqxdh.VerifiedInitKex)
    (valid : pqxdh.validate_init_kex ⟨before.state.fields.identity_key, before.pre_key, value, before.pq_key⟩ = .ok (.Ok registration)) :
    ∃ accepted, before.resume (.Some value.to_slice) = .ok (.Accepted accepted) := by
  rw [matched before value.to_slice matching]
  simp only [afterCopy, stage, copy_array, bind_tc_ok, authentication.OwnedInitFields.fields,
    pqxdh.InitKex.from_encoded, valid, session.RegistrationBinding.new]
  exact ⟨_, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.matched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.matched
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.pq_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.pq_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.pre_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.pre_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.one_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.one_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.afterCopy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlIncomingEdProgress.afterCopy
