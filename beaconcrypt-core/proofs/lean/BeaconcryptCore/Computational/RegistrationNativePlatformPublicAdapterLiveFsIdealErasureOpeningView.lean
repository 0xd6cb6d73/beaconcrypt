-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFinishPrepare

/-! Actual initial byte admission and typed publication share the same kernel and plaintext. At the selected initial opening, the approved Fits properties preserve admission while the application suffix is retained only by length; no keep-of-suffix or caller plaintext equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open PqxdhRecordLiftInterface
open BeaconcryptCore.Refinement BeaconcryptCore.Refinement.RegistrationInputs
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The selected hidden completion's actual dual application carrier depends on admission inputs only through length and the authenticated prefix. -/
theorem selected_after_open_view_equal (agreement : agreement.BeaconAgreement)
    (rejected : pqxdh.BeaconAborted) (kernel : Kernel) (hidden : initialReceiveLineage kernel = true)
    (left right : record.OpenedRecord (Slice U8))
    (key_same : left.key_id = right.key_id)
    (length_same : left.plaintext.val.length = right.plaintext.val.length)
    (prefix_same : (left.plaintext.val.take 8).map absByte = (right.plaintext.val.take 8).map absByte) :
    openingInstallView .serverToBeacon 0 (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel (.Some left)) =
    openingInstallView .serverToBeacon 0 (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen
      agreement rejected kernel (.Some right)) := by
  rw [after_open_exact, after_open_exact, length_same, key_same, prefix_same]
  split
  · simp only [openingInstallView, completedInstallView, admittedOpened, completionErase,
      initialSite, decide_true, ite_true, hidden, applicationView, Slice.drop, List.length_drop, length_same]
  · rfl

/-- Canonical selected admission consumes only the kept whole plaintext, preserving the original full kernel and all other coordinates. -/
noncomputable def erasedSelectedCompletion {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted) (kernel : Kernel)
    (keyId sequence : U64) (value : Kept) :=
  openingInstallView .serverToBeacon 0
    (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement rejected kernel
      (.Some ⟨keptOpenedSlice keep value, keyId, sequence⟩))

/-- Fits internally supplies actual whole-plaintext length and first-eight-byte agreement with its representative. -/
theorem selected_after_open_kept {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (fits : Fits keep .serverToBeacon 0)
    (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted) (kernel : Kernel)
    (hidden : initialReceiveLineage kernel = true) (input : Slice U8) (keyId sequence : U64) :
    openingInstallView .serverToBeacon 0
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement rejected kernel
        (.Some ⟨input, keyId, sequence⟩)) =
    erasedSelectedCompletion keep agreement rejected kernel keyId sequence (keep (input.val.map absByte)) := by
  unfold erasedSelectedCompletion
  apply selected_after_open_view_equal agreement rejected kernel hidden
  · rfl
  · have same := fits_length fits (kept_opened_slice_actual keep input)
    simpa only [List.length_map] using same.symm
  · have same := fits_prefix fits rfl (kept_opened_slice_actual keep input)
    simpa only [List.map_take] using same.symm

/-- A real first-opening next chain gives the selected completion factor with no separate lineage promise. -/
theorem first_completion_kept {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (fits : Fits keep .serverToBeacon 0) (agreement : agreement.BeaconAgreement)
    (send receive : ChainH) (index : Nat) (material : Slot) (context : record.OpenFrameContext) (input : Slice U8) :
    openingInstallView .serverToBeacon 0 (InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive (.serverToBeacon, .lineage index) material context)
      (.Some input)) =
    erasedSelectedCompletion keep agreement ⟨agreement.candidate.server_binding.identity_key_id⟩
      (PqxdhServerAuthBeaconFirstOpening.published send (.serverToBeacon, .lineage index))
      context.sender_kid 1#u64 (keep (input.val.map absByte)) := by
  rw [first_completed_some]
  exact selected_after_open_kept keep fits agreement _ _ (published_receive_lineage send index) input context.sender_kid 1#u64

/-- The same supported hidden first step supplies the exact selected receive lineage internally. -/
theorem hidden_first_completion_kept {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (fits : Fits keep .serverToBeacon 0) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (derived : ChainH × Slot) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (supported : derived ∈ support (step first)) (hidden : derived.2 = .hidden nonce)
    (agreement : agreement.BeaconAgreement) (context : record.OpenFrameContext) (input : Slice U8) :
    openingInstallView .serverToBeacon 0 (InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening second first derived.1 derived.2 context) (.Some input)) =
    erasedSelectedCompletion keep agreement ⟨agreement.candidate.server_binding.identity_key_id⟩
      (PqxdhServerAuthBeaconFirstOpening.published second derived.1)
      context.sender_kid 1#u64 (keep (input.val.map absByte)) := by
  obtain ⟨direction, index, firstEq, nextEq⟩ := step_hidden_lineage first derived nonce supported hidden
  have actualDirection := (initial_chains_directions kdf reference first second found).1
  rw [firstEq] at actualDirection
  change direction = .serverToBeacon at actualDirection
  subst direction
  rw [nextEq]
  exact first_completion_kept keep fits agreement second first (index + 1) derived.2 context input

/-- The actual optional reply records the kept whole plaintext only when present. -/
def keptPayloadReply {Kept : Type} (keep : Pqxdh.Bytes → Kept) : core.option.Option (Slice U8) → Option Kept
  | .None => none
  | .Some input => some (keep (input.val.map absByte))

/-- The selected first completion consumes one optional kept reply; its refusal branch retains the original no-plaintext computation. -/
noncomputable def erasedFirstReplyCompletion {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (agreement : agreement.BeaconAgreement) (send receive next : ChainH) (material : Slot)
    (context : record.OpenFrameContext) (reply : Option Kept) :=
  match reply with
  | none => openingInstallView .serverToBeacon 0 (InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening send receive next material context) .None)
  | some value => erasedSelectedCompletion keep agreement ⟨agreement.candidate.server_binding.identity_key_id⟩
      (PqxdhServerAuthBeaconFirstOpening.published send next) context.sender_kid 1#u64 value

/-- Every actual optional payload reply factors through its kept whole plaintext at the same hidden first-step result. -/
theorem hidden_first_reply_kept {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (fits : Fits keep .serverToBeacon 0) (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reference : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (first second : ChainH)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH kdf reference = some (first, second))
    (derived : ChainH × Slot) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (supported : derived ∈ support (step first)) (hidden : derived.2 = .hidden nonce)
    (agreement : agreement.BeaconAgreement) (context : record.OpenFrameContext)
    (reply : core.option.Option (Slice U8)) :
    openingInstallView .serverToBeacon 0 (InitialOpening.completed agreement
      (PqxdhServerAuthBeaconFirstOpening.opening second first derived.1 derived.2 context) reply) =
    erasedFirstReplyCompletion keep agreement second first derived.1 derived.2 context (keptPayloadReply keep reply) := by
  cases reply with
  | none => rfl
  | some input =>
    exact hidden_first_completion_kept keep fits kdf reference first second found derived nonce
      supported hidden agreement context input

/-- The actual ABI conversion preserves all bytes when representable and otherwise returns the original absent result. -/
theorem kept_opened_bytes_some {Kept : Type} (keep : Pqxdh.Bytes → Kept) (bytes : Pqxdh.Bytes) :
    keptPayloadReply keep (RegistrationAuthenticationShared.openedBytes (some bytes)) =
      if bytes.length ≤ Std.Usize.max then some (keep bytes) else none := by
  by_cases representable : bytes.length ≤ Std.Usize.max
  · simp only [RegistrationAuthenticationShared.openedBytes, dite_eq_left representable,
      ite_eq_left representable, keptPayloadReply, List.map_map, Function.comp_def,
      BeaconcryptCore.Refinement.ProtocolComposition.absByte_concreteByte, List.map_id']
  · simp only [RegistrationAuthenticationShared.openedBytes, dite_eq_right representable,
      ite_eq_right representable, keptPayloadReply]

/-- Canonical ABI admission retains its exact Usize gate using the internally determined plaintext length. -/
noncomputable def erasedOpenedReply {Kept : Type} (keep : Pqxdh.Bytes → Kept) (reply : Option Kept) : Option Kept :=
  match reply with
  | none => none
  | some value => if lengthFor keep value ≤ Std.Usize.max then some value else none

/-- Fits supplies the actual representability check internally, so the complete ABI optional reply factors through the kept source reply. -/
theorem opened_bytes_kept {Kept : Type} (keep : Pqxdh.Bytes → Kept) {direction : Direction} {position : Nat}
    (fits : Fits keep direction position) (reply : Option Pqxdh.Bytes) :
    keptPayloadReply keep (RegistrationAuthenticationShared.openedBytes reply) =
      erasedOpenedReply keep (reply.map keep) := by
  cases reply with
  | none => rfl
  | some bytes =>
    rw [kept_opened_bytes_some]
    simp only [Option.map_some, erasedOpenedReply, lengthFor_actual keep fits bytes]

/-- The actual compound payload callback jointly retains its ABI reply and complete reached state with precisely the original post-callback mask. -/
theorem payload_masked_kept_run {Kept : Type} (keep : Pqxdh.Bytes → Kept)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (material : Slot) (prepared : U64) (payload : Slice U8) (context : record.OpenFrameContext)
    (before : State n source P KemSK) :
    (fun result => (keptPayloadReply keep result.1, slotView direction position result.2)) <$>
      ((InitialOpening.payloadMaskedWord material prepared payload context).run before) =
    (fun result => (erasedOpenedReply keep (result.1.map keep),
      maskViewedSlot (source := source) (slotView direction position result.2))) <$>
      ((InitialOpening.payloadWord material prepared payload context).run before) := by
  rw [InitialOpening.payloadMaskedWord, finish_native_run]
  simp only [InitialOpening.payloadAbiWord, StateT.run_map, Functor.map_map]
  apply congrArg (fun post => post <$> (InitialOpening.payloadWord material prepared payload context).run before)
  funext result
  simp only [opened_bytes_kept keep fits result.1, slotView_mask_current]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_after_open_view_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_after_open_view_equal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSelectedCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedSelectedCompletion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_after_open_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_after_open_kept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completion_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completion_kept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_kept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.keptPayloadReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.keptPayloadReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstReplyCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedFirstReplyCompletion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_reply_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_reply_kept

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_after_open_kept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.selected_after_open_view_equal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kept_opened_slice_actual]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_kept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.first_completion_kept,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.step_hidden_lineage,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_chains_directions]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_reply_kept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.hidden_first_completion_kept]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kept_opened_bytes_some' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kept_opened_bytes_some
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedOpenedReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedOpenedReply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.opened_bytes_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.opened_bytes_kept
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.opened_bytes_kept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.kept_opened_bytes_some,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.lengthFor_actual]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_kept_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_kept_run
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.payload_masked_kept_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.finish_native_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.opened_bytes_kept]
