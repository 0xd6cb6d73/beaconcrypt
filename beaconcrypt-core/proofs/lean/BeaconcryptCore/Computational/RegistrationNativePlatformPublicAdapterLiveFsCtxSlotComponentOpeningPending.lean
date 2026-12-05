-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentProvider

/-! The actual first-opening object retains both directional chains and every original public control/window field while carrying opaque material slots. Pure material interpretation restores the literal handle object without injectivity, freshness, source-run or reply-success premises. Optional publication keeps the full Rust result and rollback behavior. This carrier bridge performs no hash or opening query. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening
open RawCtxSelectedMessageKey (Slot interpret)
open RawCtxMaterialInterpretation RawCtxInterpretedOpening

/-- The first opening retains independent directional send/receive handles and opaque material slots. -/
abbrev Pending := Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot record.OpenFrameContext

/-- The literal original pending control and window are retained, with old and advanced chains kept distinct. -/
def firstPending (committed : registration.BeaconRecordCommitment)
    (first second : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) (advanced : Kernel) (material : Slot) : Pending :=
  let raw := committed.pending.pending.opening
  let prepared : PreparedReceive RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot := match raw.prepared with
    | .PreparedReceiveCachedCase cached => .PreparedReceiveCachedCase cached
    | .PreparedReceiveFutureCase future => .PreparedReceiveFutureCase
        { mapPending Slot.known (RawCtxChainInterpretation.mapPendingChain (fun _ => advanced.receive_chain) future) with
          target_material := material }
  ⟨mapRefined Slot.known (RawCtxChainInterpretation.mapChains (fun _ => second) (fun _ => first) raw.entry.refined),
    raw.context, prepared⟩

/-- Source interpretation restores the exact original first-opening object, including every old slot and prepared branch. -/
theorem first_pending_source (key : CtxRomAuth.CtxKey) (committed : registration.BeaconRecordCommitment)
    (first second : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) (advanced : Kernel) (material : Slot) :
    mapOpening (RawCtxSelectedMessageKey.interpret key) (firstPending committed first second advanced material) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.firstOpeningPendingH committed first second (projectKernel key advanced) (RawCtxSelectedMessageKey.interpret key material) := by
  cases prepared : committed.pending.pending.opening.prepared <;>
    simp only [firstPending, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.firstOpeningPendingH, prepared, mapOpening, mapPrepared,
      mapPending, RawCtxChainInterpretation.mapPendingChain,
      RawCtxSelectedMessageKey.known_slots, projectKernel, mapRefined]

/-- Replacing only material payloads retains the exact source prepared sequence in both cached and future cases. -/
theorem first_sequence (key : CtxRomAuth.CtxKey) (committed : registration.BeaconRecordCommitment)
    (first second : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (advanced : Kernel) (material : Slot) :
    sequence (firstPending committed first second advanced material) =
      sequence (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.firstOpeningPendingH committed first second
        (projectKernel key advanced) (RawCtxSelectedMessageKey.interpret key material)) := by
  exact (sequence_map (RawCtxSelectedMessageKey.interpret key)
    (firstPending committed first second advanced material)).symm.trans
      (congrArg sequence (first_pending_source key committed first second advanced material))

/-- The original optional record wrapper keeps source rollback and every cached/future publication result. -/
def finish {Plaintext : Type} (pending : Pending) (reply : core.option.Option Plaintext) :
    RustM (Kernel × core.option.Option (record.OpenedRecord Plaintext)) :=
  match reply with
  | .None => RawCtxInterpretedOpening.finish pending .None
  | .Some plaintext => do
      let seq ← sequence pending
      RawCtxInterpretedOpening.finish pending (.Some ⟨plaintext, pending.context.sender_kid, seq⟩)

/-- Material interpretation commutes with the entire optional record finish, without successful opening or publication assumptions. -/
theorem finish_source {Plaintext : Type} (key : CtxRomAuth.CtxKey)
    (pending : Pending) (reply : core.option.Option Plaintext) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish
      (mapOpening (RawCtxSelectedMessageKey.interpret key) pending) reply =
      (fun result => (projectKernel key result.1, result.2)) <$> finish pending reply := by
  cases reply with
  | none => exact RawCtxInterpretedOpening.finish_map (RawCtxSelectedMessageKey.interpret key) pending .None
  | some plaintext =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenKernel.finish, finish,
        sequence_map, map_bind]
      congr 1
      funext seq
      exact RawCtxInterpretedOpening.finish_map (RawCtxSelectedMessageKey.interpret key) pending
        (.Some (⟨plaintext, pending.context.sender_kid, seq⟩ : record.OpenedRecord Plaintext))

/-- The exact prepared sequence getter is total for both original directional chain carriers. -/
theorem sequence_total {Material : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material record.OpenFrameContext) :
    ∃ value, sequence pending = ok value := by
  cases prepared : pending.prepared <;> simp only [RawCtxInterpretedOpening.sequence, prepared] <;> exact ⟨_, rfl⟩

/-- Chain-only interpretation transfers the original getter totality without changing any cached/mistagged material branch. -/
theorem material_total {Material : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material record.OpenFrameContext) :
    ∃ value, material pending = ok value := by
  simpa only [RawCtxChainInterpretation.opening_material_chains] using
    RawCtxInterpretedArguments.material_total
      (RawCtxChainInterpretation.mapOpeningChains
        (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused)
        (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.unused) pending)

/-- Only the actual total getters supply the optional material and unchanged sequence/context to a flat opening callback. -/
noncomputable def arguments {Material : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material record.OpenFrameContext) :
    Option (RawCtxInterpretedArguments.Input Material record.OpenFrameContext) :=
  match (material_total pending).choose with
  | .None => none
  | .Some selected => some ⟨selected, (sequence_total pending).choose, pending.context⟩

/-- Exact optional flat arguments commute with material interpretation, retaining missing and mistagged slots and allowing aliases. -/
theorem arguments_map {Material Value : Type} (interpret : Material → Value)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material record.OpenFrameContext) :
    arguments (mapOpening interpret pending) = (arguments pending).map (RawCtxInterpretedArguments.mapInput interpret) := by
  have hm : (material_total (mapOpening interpret pending)).choose =
      mapOption interpret (material_total pending).choose := by
    apply RustM.ok.inj
    exact (material_total (mapOpening interpret pending)).choose_spec.symm.trans
      ((material_map interpret pending).trans (by
        simpa only [rust_map_ok] using congrArg (fun result => mapOption interpret <$> result)
          (material_total pending).choose_spec))
  have hs : (sequence_total (mapOpening interpret pending)).choose = (sequence_total pending).choose := by
    apply RustM.ok.inj
    exact (sequence_total (mapOpening interpret pending)).choose_spec.symm.trans
      ((sequence_map interpret pending).trans (sequence_total pending).choose_spec)
  simp only [arguments, hm, hs]
  cases (material_total pending).choose <;> rfl

/-- Successful completion changes only the carried kernel, preserving the exact established control, binding and application. -/
def mapCompleted {A B : Type} (change : A → B)
    (value : RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed A) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed B :=
  ⟨value.control, value.binding, change value.kernel, value.application⟩

/-- Every original plaintext/key-id/binding gate is independent of the carried kernel, including all failures and refusals. -/
theorem after_open_map {A B : Type} (change : A → B)
    (agreement : agreement.BeaconAgreement) (rejected : pqxdh.BeaconAborted)
    (entry : A) (opened : core.option.Option (record.OpenedRecord (Slice U8))) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement rejected (change entry) opened =
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome (mapCompleted change)
        (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement rejected entry opened) := by
  cases opened with
  | none => rfl
  | some record =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen]
      repeat' first
        | rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind]
        | congr 1; funext value
        | split
      all_goals first
        | rfl
        | rcases value with ⟨header, application⟩
          simp only [Aeneas.Std.uncurry]
          repeat' first
            | rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind]
            | congr 1; funext value
            | split
          all_goals rfl

/-- Exact original completion checks follow the same optional publication and retain the opaque directional kernel. -/
def completed (agreement : agreement.BeaconAgreement) (pending : Pending)
    (plaintext : core.option.Option (Slice U8)) :
    RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.Completed Kernel) pqxdh.BeaconAborted) := do
  let keyId ← pqxdh.BeaconRegistrationCandidate.server_key_id agreement.candidate
  let rejected ← pqxdh.BeaconAborted.new keyId
  let (entry, opened) ← finish pending plaintext
  RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.afterOpen agreement rejected entry opened

/-- The complete original optional plaintext admission restores every Rust/abort outcome under material-only interpretation. -/
theorem completed_source (key : CtxRomAuth.CtxKey) (agreement : agreement.BeaconAgreement)
    (pending : Pending) (plaintext : core.option.Option (Slice U8)) :
    RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish agreement
      (mapOpening (RawCtxSelectedMessageKey.interpret key) pending) plaintext =
      RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome (mapCompleted (projectKernel key))
        (completed agreement pending plaintext) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialOpenPrivate.finish completed
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind]
  congr 1
  funext keyId
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind]
  congr 1
  funext rejected
  rw [finish_source]
  simp only [bind_map_left]
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion.outcome_bind]
  congr 1
  funext produced
  exact after_open_map (projectKernel key) agreement rejected produced.1 produced.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.Pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.Pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.firstPending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.firstPending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_pending_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_pending_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_sequence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.sequence_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.sequence_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.material_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.material_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.arguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.arguments

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.arguments_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.arguments_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mapCompleted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.mapCompleted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_open_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_open_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_pending_source includes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.known_slots]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_sequence includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.first_pending_source,
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.sequence_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.finish_source includes [
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.finish_map,
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.sequence_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.arguments_map includes [
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.material_map,
  BeaconcryptCore.Computational.RawCtxInterpretedOpening.sequence_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.material_total includes [
  BeaconcryptCore.Computational.RawCtxChainInterpretation.opening_material_chains,
  BeaconcryptCore.Computational.RawCtxInterpretedArguments.material_total]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.completed_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.finish_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.after_open_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.InitialOpening.firstPending excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source]
