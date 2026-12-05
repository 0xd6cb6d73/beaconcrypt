-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger
/-! The actual hidden material Finish keeps its original installation/abort/owner controller. The existing fine primitive marker projection commutes with that continuation; no success-only phase or installation assumption is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open PqxdhRecordLiftInterface (EnvEffects Slot KernelRef)
open RegistrationBeaconReferenceNativeRecord (erase)
variable {n : Nat} {Auxiliary : Type} {source : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The actual hidden frontend expands to the same source opening and literal hidden-slot installer, including all charge and failure branches. -/
theorem hidden_chosen (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (environment : QueryImpl (EnvEffects n) m) (owner : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (slot : Slot n) (material : PqxdhDeploymentHiddenLayout.Material) :
    RegistrationNativePlatformBeaconMaterialFrontend.chosen (Auxiliary := Auxiliary) crypto writer environment owner ready (.hidden ⟨slot, material⟩) = (do
      let _ ← StateT.lift (RegistrationBeaconMaterialRead.charge .initialKdf)
      let _ ← if RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
        (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
        then StateT.lift (RegistrationBeaconMaterialRead.charge .ratchetKdf) else pure ()
      let opened ← StateT.lift (simulateQ (RegistrationBeaconChargedSource.primitive
        (RegistrationBeaconMaterialRead.read environment crypto writer))
          (RegistrationBeaconSeed.program crypto ready.descriptor (PqxdhDeploymentHiddenLayout.joinOutput material RegistrationBeaconSeed.fixedSeed)))
      RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden slot) opened) := by
  apply StateT.ext
  intro current
  apply StateT.ext
  intro env
  unfold RegistrationNativePlatformBeaconMaterialFrontend.chosen RegistrationNativePlatformBeaconMaterialFrontend.program
    RegistrationNativePlatformPairedBeaconOwner.publicBranch RegistrationNativePlatformPairedBeaconOwner.publicHidden
    RegistrationNativePlatformPairedBeaconOwner.hiddenStage
  by_cases valid : RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
  all_goals simp only [valid, ite_true, ite_false, StateT.run_bind, StateT.run_lift,
    RegistrationBeaconMaterialRead.charge, StateT.run_modify, pure_bind, simulateQ_bind,
    bind_pure_comp, bind_map_left]
  all_goals simp only [RegistrationBeaconMaterialRead.primitive_program (n := n) (Auxiliary := Auxiliary) environment crypto writer]
  all_goals simp only [bind_assoc]
  all_goals apply bind_congr
  all_goals rintro ⟨opened, reached⟩
  all_goals
    have transported := RegistrationNativePlatformBeaconMaterialFrontend.installed_run environment owner current (fun _ => .hidden slot) opened reached
    simpa only [RegistrationNativePlatformBeaconMaterialFrontend.installed, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, simulateQ_bind, bind_map_left] using transported

/-- The fine source primitive marker erasure preserves the full literal installation and abort continuation. -/
theorem installed_erased (environment : QueryImpl (EnvEffects n) m) (owner current : SelectedOwner source)
    (kernel : beaconcrypt_core.registration.CompletedBeacon → KernelRef n)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (before : EnvState Auxiliary) :
    (fun result => (result.1, erase result.2)) <$>
      (((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner kernel opened).run current).run before) =
      (((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner kernel opened).run current).run (erase before)) := by
  cases opened with
  | fail error | div =>
    simp only [RegistrationNativePlatformBeaconMaterialFrontend.installed, RegistrationNativePlatformPairedBeaconService.after,
      RegistrationNativePlatformBeaconMaterialFrontend.after, RegistrationNativePlatformBeaconMaterialFrontend.abort,
      seqRight_eq_bind, StateT.run_bind, StateT.run_map, StateT.run_lift, pure_bind,
      bind_pure_comp, map_pure, Functor.map_map, erase]
  | ok result => cases result with
    | Err error =>
      simp only [RegistrationNativePlatformBeaconMaterialFrontend.installed, RegistrationNativePlatformPairedBeaconService.after,
        RegistrationNativePlatformBeaconMaterialFrontend.after, RegistrationNativePlatformBeaconMaterialFrontend.abort,
        seqRight_eq_bind, StateT.run_bind, StateT.run_map, StateT.run_lift, pure_bind,
        bind_pure_comp, map_pure, Functor.map_map, erase]
    | Ok completed =>
      simp only [RegistrationNativePlatformBeaconMaterialFrontend.installed, RegistrationNativePlatformPairedBeaconService.after,
        StateT.run_bind, StateT.run_lift, bind_pure_comp, map_bind, bind_map_left]
      apply bind_congr
      intro accepted
      cases accepted <;> simp [RegistrationNativePlatformBeaconMaterialFrontend.after,
        RegistrationNativePlatformBeaconMaterialFrontend.abort, StateT.run_map, StateT.run_lift,
        StateT.run_modify, StateT.run_pure, bind_pure_comp, Functor.map_map, erase]

private theorem installed_bind (environment : QueryImpl (EnvEffects n) m) (owner current : SelectedOwner source)
    (kernel : registration.CompletedBeacon → KernelRef n) (body : m (RustM RegistrationBeaconRecordExecutor.Result × EnvState Auxiliary)) :
    (fun result => (result.1, erase result.2)) <$> (do
      let result ← body
      ((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner kernel result.1).run current).run result.2) = (do
      let result ← Prod.map id erase <$> body
      ((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner kernel result.1).run current).run result.2) := by
  simp only [map_bind, bind_map_left, Prod.map_def, id_eq]
  apply bind_congr
  rintro ⟨opened, after⟩
  exact installed_erased environment owner current kernel opened after

/-- The full actual hidden Finish opening/install/abort controller retains every environment field after only its existing fine marker erasure. -/
theorem chosen_erased (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (environment : QueryImpl (EnvEffects n) m) (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready) (slot : Slot n) (material : PqxdhDeploymentHiddenLayout.Material)
    (before : EnvState Auxiliary) :
    (fun result => (result.1, erase result.2)) <$>
      (((RegistrationNativePlatformBeaconMaterialFrontend.chosen crypto writer environment owner ready (.hidden ⟨slot, material⟩)).run current).run before) = (do
      let opened ← simulateQ environment (RegistrationBeaconRecordSourceProgram.fromOutput crypto writer ready.descriptor
        (PqxdhDeploymentHiddenLayout.joinOutput material RegistrationBeaconSeed.fixedSeed))
      ((RegistrationNativePlatformBeaconMaterialFrontend.installed environment owner (fun _ => .hidden slot) opened).run current).run (erase before)) := by
  rw [hidden_chosen]
  by_cases valid : RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
  all_goals simp only [valid, ite_true, ite_false, StateT.run_bind, StateT.run_lift,
    RegistrationBeaconMaterialRead.charge, StateT.run_modify, pure_bind, bind_pure_comp, bind_map_left]
  all_goals rw [installed_bind, RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.primitive_program_erased]
  all_goals simp only [bind_map_left,
    ←RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.source_program, erase]

omit [Monad m] [LawfulMonad m] in
/-- The selected source-stage compiler has the same literal installer and owner controller after the existing fine marker erasure. -/
theorem selected_erased (owner current : SelectedOwner source)
    (ready : RegistrationBeaconReferenceRoot.Ready)
    (reference : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (before : EnvState Auxiliary) :
    (fun result => (result.1, erase result.2)) <$>
      (((RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected owner ready reference).run current).run before) = (do
      let opened ← simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client ready.descriptor reference.nonce RegistrationBeaconSeed.fixedSeed)
      ((RegistrationNativePlatformBeaconMaterialFrontend.installed RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.environment
        owner (fun _ => .hidden reference.slot) opened).run current).run (erase before)) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon.selected
  by_cases valid : RawCtxReceive.ValidFrame ready.descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes ready.descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame ready.descriptor)
  all_goals simp only [valid, ite_true, ite_false, StateT.run_bind, StateT.run_lift,
    RegistrationBeaconMaterialRead.charge, StateT.run_modify, pure_bind, bind_pure_comp, bind_map_left]
  all_goals rw [map_bind]
  all_goals apply bind_congr
  all_goals intro opened
  all_goals exact installed_erased _ owner current _ opened _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.hidden_chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.hidden_chosen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.installed_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.installed_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.chosen_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.chosen_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.selected_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageContinuation.selected_erased
