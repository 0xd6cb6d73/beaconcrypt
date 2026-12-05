-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
/-! The exact selected-owner response authentication and root-reference preparation do not inspect the fine record journal. Their original agreement request log, receipts, terminal phase change and every lower oracle query are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Literal source agreement callbacks append their original request and forward their unchanged public/primitive computation. -/
theorem backend_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : SelectedOwner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain) :
    RegistrationStateView.Stable erase (RegistrationBeaconReferenceCompiler.backend (n := n) (Auxiliary := Auxiliary) setup owner oneTime query) := by
  unfold RegistrationBeaconReferenceCompiler.backend
  exact RegistrationStateView.bind_stable erase _ _ (env_modify_frame _ (fun _ => rfl))
    (fun _ => env_external_frame _)

/-- The entire actual finite root-reference collection preserves the fine journal quotient. -/
theorem collect_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : SelectedOwner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    RegistrationStateView.Stable erase (RegistrationBeaconReferenceCompiler.collect (n := n) (Auxiliary := Auxiliary) setup owner oneTime authenticated) := by
  unfold RegistrationBeaconReferenceCompiler.collect
  apply RegistrationStateView.program_stable erase erase_idem
  intro query
  cases query <;> simp only [PqxdhPhase2GapDhSource.prefixImpl, RegistrationBeaconRootInterpreter.auxImpl]
  all_goals first
    | exact RegistrationStateView.program_stable erase erase_idem _ (backend_frame setup owner oneTime) _
    | exact RegistrationStateView.bind_stable erase _ _ (env_modify_frame _ (fun _ => rfl))
        (fun _ => RegistrationStateView.pure_stable erase erase_idem _)

/-- The original collect-then-root-prepare controller retains every optional preparation result and source request. -/
theorem agreement_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : SelectedOwner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    RegistrationStateView.Stable erase (RegistrationBeaconReferenceCompiler.agreement (n := n) (Auxiliary := Auxiliary) setup owner oneTime authenticated) := by
  unfold RegistrationBeaconReferenceCompiler.agreement
  apply RegistrationStateView.bind_stable erase _ _ (collect_frame setup owner oneTime authenticated)
  intro pending
  cases pending with
  | none => exact RegistrationStateView.pure_stable erase erase_idem _
  | some pending => exact env_external_frame _

attribute [local irreducible] RegistrationResponseExecutor.begin

/-- Authentication, malformed packets and terminal owner consumption all satisfy the exact both-poststate journal quotient. -/
theorem preparation_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (packet : Option registration.ResponsePacket) :
    Frame (RegistrationBeaconReferenceCompiler.finishPreparation (n := n) (Auxiliary := Auxiliary) setup source packet) := by
  unfold RegistrationBeaconReferenceCompiler.finishPreparation
  apply bind_frame _ _ get_frame
  intro owner
  cases phase : owner.phase with
  | fresh | freshWithCoins scalar | established completed | aborted control => exact pure_frame _
  | initSent pending oneTime =>
    simp only
    cases aborted : pending.aborted_state with
    | fail error | div => exact pure_frame _
    | ok aborted =>
      apply bind_frame _ _ (set_frame _)
      intro changed
      apply bind_frame _ _ (external_frame _)
      intro accepted
      cases accepted with
      | fail error | div => exact pure_frame _
      | ok result => cases result with
        | Err error => cases error with
          | Rejected _ =>
            simp only [seqRight_eq_bind]
            exact bind_frame _ _ (modify_frame _) (fun _ => pure_frame _)
          | Aborted _ => exact pure_frame _
        | Ok authenticated => exact map_frame _ _ (lift_frame _ (agreement_frame setup owner oneTime authenticated))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.backend_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.backend_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.collect_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.collect_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.agreement_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.agreement_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.preparation_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFramePreparation.preparation_frame
