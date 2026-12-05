-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial
/-! The entire literal masked Finish callback satisfies the both-poststate fine request-journal quotient. Its authentication prefix, eager material demand, selected/known opening branches and all abort/install effects are derived from their actual source controllers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation
open RegistrationBeaconReferenceCompiler (SelectedOwner)
variable {n : Nat} {Auxiliary I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The exact selected opening keeps its source charges, CTX program and install gate independently of earlier fine markers. -/
theorem selected_frame (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n) :
    Frame (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected (Auxiliary := Auxiliary) owner ready reference) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  apply bind_frame _ _ (lift_frame _ (charge_frame _))
  intro charged
  split
  · apply bind_frame _ _ (lift_frame _ (charge_frame _))
    intro charged
    apply bind_frame _ _ (external_frame _)
    intro opened
    exact installed_frame _ owner _ opened
  · apply bind_frame _ _ (external_frame _)
    intro opened
    exact installed_frame _ owner _ opened

theorem branch_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) :
    Frame (RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch (Auxiliary := Auxiliary)
      crypto writer selectedSlot knownKeys owner ready choice) := by
  cases choice with
  | known output => exact chosen_frame _ crypto writer owner ready (.known output)
  | hidden reference =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.branch]
    split
    · exact selected_frame owner ready reference
    · exact chosen_frame _ crypto writer owner ready _

theorem prepared_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (packet : Option registration.ResponsePacket) :
    Frame (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.prepared (n := n) (Auxiliary := Auxiliary) setup source packet) :=
  interpret_frame _ _ (interpret_frame _ _ (preparation_frame setup packet))

theorem complete_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) :
    Frame (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete (n := n) (KemSK := KemSK)
      (Auxiliary := Auxiliary) crypto writer selectedSlot knownKeys owner ready) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete
  apply bind_frame _ _ (external_frame _)
  intro choice
  cases choice with
  | none => exact bind_frame _ _ (abort_frame _ owner) (fun _ => pure_frame _)
  | some choice => exact interpret_frame _ _ (branch_frame crypto writer selectedSlot knownKeys owner ready choice)

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.complete

theorem after_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (owner : SelectedOwner source)
    (result : RustM (Option RegistrationBeaconReferenceRoot.Ready)) :
    Frame (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after (n := n) (KemSK := KemSK)
      (Auxiliary := Auxiliary) crypto writer selectedSlot knownKeys owner result) := by
  cases result with
  | fail error | div => exact bind_frame _ _ (abort_frame _ owner) (fun _ => pure_frame _)
  | ok result => cases result with
    | none => exact bind_frame _ _ (abort_frame _ owner) (fun _ => pure_frame _)
    | some ready => exact complete_frame crypto writer selectedSlot knownKeys owner ready

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.after

/-- This closed actual Finish law requires neither a source-run equality, a freshness predicate nor a caller continuation frame. -/
theorem finish_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (packet : Option registration.ResponsePacket) :
    Frame (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish (n := n) (Auxiliary := Auxiliary)
      setup wire selectedSlot knownKeys source packet) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish
  apply bind_frame _ _ get_frame
  intro owner
  cases phase : owner.phase with
  | fresh | freshWithCoins scalar | established completed | aborted control => exact pure_frame _
  | initSent pending oneTime =>
    simp only
    cases aborted : pending.aborted_state with
    | fail error | div => exact pure_frame _
    | ok aborted =>
      apply bind_frame _ _ (prepared_frame setup packet)
      intro result
      cases result with
      | fail error => exact after_frame setup.source wire.frameWrite selectedSlot knownKeys owner (.fail error)
      | div => exact after_frame setup.source wire.frameWrite selectedSlot knownKeys owner .div
      | ok outcome => cases outcome with
        | rejected => exact pure_frame _
        | finished ready => exact after_frame setup.source wire.frameWrite selectedSlot knownKeys owner (.ok ready)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.selected_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.selected_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.branch_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.branch_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.prepared_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.prepared_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.complete_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.complete_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.after_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.after_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.finish_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameFinish.finish_frame
