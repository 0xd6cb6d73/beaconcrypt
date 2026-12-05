-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon
/-! The actual material opening continuation appends fine markers without reading earlier ones. All shared primitive/World effects, original optional plaintext replies and installed owner phases remain exact under the both-poststate journal quotient. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
variable {n : Nat} {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem charge_frame (kind : RegistrationWorldAgreement.RecordCall) :
    RegistrationStateView.Stable erase (RegistrationBeaconMaterialRead.charge (Auxiliary := Auxiliary) (m := m) kind) :=
  env_modify_frame _ (fun _ => rfl)

theorem read_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    RegistrationStateView.Stable erase (RegistrationBeaconMaterialRead.read (Auxiliary := Auxiliary) environment crypto writer query) := by
  unfold RegistrationBeaconMaterialRead.read
  exact RegistrationStateView.bind_stable erase _ _ (charge_frame _) (fun _ => env_external_frame _)

theorem primitive_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RawCtxWholeOwner.PrimitiveSpec.Domain) :
    RegistrationStateView.Stable erase (RegistrationBeaconChargedSource.primitive
      (RegistrationBeaconMaterialRead.read (Auxiliary := Auxiliary) environment crypto writer) query) := by
  unfold RegistrationBeaconChargedSource.primitive QueryImpl.compose
  exact RegistrationStateView.program_stable erase erase_idem _ (read_frame environment crypto writer) _

/-- Installing the exact original completed capability never reads this private journal. -/
theorem install_after_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (owner : Nat) (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n)
    (result : RustM RegistrationBeaconRecordExecutor.Result) :
    RegistrationStateView.Stable erase (RegistrationNativePlatformPairedBeaconService.after
      (fun query => StateT.lift (environment query)) owner kernel result : StateT (EnvState Auxiliary) m _) := by
  cases result with
  | fail error | div => exact RegistrationStateView.pure_stable erase erase_idem _
  | ok result => cases result with
    | Err error => exact RegistrationStateView.pure_stable erase erase_idem _
    | Ok completed =>
      exact RegistrationStateView.bind_stable erase _ _ (env_external_frame _)
        (fun _ => RegistrationStateView.pure_stable erase erase_idem _)

theorem abort_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m) (owner : SelectedOwner source) :
    Frame (RegistrationNativePlatformBeaconMaterialFrontend.abort (Auxiliary := Auxiliary) environment owner) :=
  bind_frame _ _ (external_frame _) (fun _ => pure_frame _)

theorem after_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m) (owner : SelectedOwner source)
    (result : RustM RegistrationNativePairedBeaconService.Result) :
    Frame (RegistrationNativePlatformBeaconMaterialFrontend.after (Auxiliary := Auxiliary) environment owner result) := by
  cases result with
  | fail error | div => exact bind_frame _ _ (abort_frame environment owner) (fun _ => pure_frame _)
  | ok result => cases result with
    | Err error => exact bind_frame _ _ (abort_frame environment owner) (fun _ => pure_frame _)
    | Ok completed => exact bind_frame _ _ (modify_frame _) (fun _ => pure_frame _)

/-- Both known and hidden actual material choices use the same source receive driver and installation gates. -/
theorem branch_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner : Nat) (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (choice : RegistrationNativePairedChoice.Choice n) :
    RegistrationStateView.Stable erase (RegistrationNativePlatformPairedBeaconOwner.publicBranch crypto
      (RegistrationBeaconChargedSource.primitive (RegistrationBeaconMaterialRead.read (Auxiliary := Auxiliary) environment crypto writer))
      (fun query => StateT.lift (environment query)) owner descriptor choice) := by
  cases choice with
  | known output =>
    unfold RegistrationNativePlatformPairedBeaconOwner.publicBranch RegistrationNativePlatformPairedBeaconOwner.knownStage
    exact RegistrationStateView.bind_stable erase _ _
      (RegistrationStateView.program_stable erase erase_idem _ (primitive_frame environment crypto writer) _)
      (fun result => install_after_frame environment owner _ result)
  | hidden reference =>
    unfold RegistrationNativePlatformPairedBeaconOwner.publicBranch RegistrationNativePlatformPairedBeaconOwner.publicHidden
      RegistrationNativePlatformPairedBeaconOwner.hiddenStage
    exact RegistrationStateView.bind_stable erase _ _
      (RegistrationStateView.program_stable erase erase_idem _ (primitive_frame environment crypto writer) _)
      (fun result => install_after_frame environment owner _ result)

/-- The entire actual charged material program projects only the fine journal on both poststates. -/
theorem program_frame (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (choice : RegistrationNativePairedChoice.Choice n) :
    Frame (RegistrationNativePlatformBeaconMaterialFrontend.program (Auxiliary := Auxiliary) crypto writer owner ready choice) := by
  unfold RegistrationNativePlatformBeaconMaterialFrontend.program
  apply bind_frame _ _ (lift_frame _ (charge_frame _))
  intro charged
  split
  · apply bind_frame _ _ (lift_frame _ (charge_frame _))
    intro charged
    apply bind_frame _ _ (lift_frame _ (branch_frame _ crypto writer owner.worldOwner ready.descriptor choice))
    intro result
    exact after_frame _ owner result
  · apply bind_frame _ _ (lift_frame _ (branch_frame _ crypto writer owner.worldOwner ready.descriptor choice))
    intro result
    exact after_frame _ owner result

/-- Arbitrary caller effects preserve the complete source quotient after the actual free material program has derived it. -/
theorem chosen_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (owner : SelectedOwner source) (ready : RegistrationBeaconReferenceRoot.Ready) (choice : RegistrationNativePairedChoice.Choice n) :
    Frame (RegistrationNativePlatformBeaconMaterialFrontend.chosen (Auxiliary := Auxiliary) crypto writer environment owner ready choice) :=
  interpret_frame environment _ (program_frame crypto writer owner ready choice)

theorem installed_frame (environment : QueryImpl (PqxdhRecordLiftInterface.EnvEffects n) m) (owner : SelectedOwner source)
    (kernel : registration.CompletedBeacon → PqxdhRecordLiftInterface.KernelRef n) (result : RustM RegistrationBeaconRecordExecutor.Result) :
    Frame (RegistrationNativePlatformBeaconMaterialFrontend.installed (Auxiliary := Auxiliary) environment owner kernel result) :=
  bind_frame _ _ (lift_frame _ (install_after_frame environment owner.worldOwner kernel result)) (fun completed => after_frame environment owner completed)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.charge_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.charge_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.read_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.read_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.primitive_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.primitive_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.install_after_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.install_after_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.abort_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.abort_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.after_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.after_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.branch_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.branch_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.program_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.chosen_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.chosen_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.installed_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameMaterial.installed_frame
