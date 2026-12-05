-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallInitialSource
/-! The actual Server schedule and complete dynamic suffix compose at their reached capability. The original two KDFs, sealing, publication and installation retain every failure and complete byte Word poststate. A taken token discharges the internal root constructor using the original invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The complete actual opaque Server service realizes the literal original initial-record completion at its actual restored root input. -/
theorem build_service_source (root : PqxdhSecretInputKdf.RootOutput)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (kind : rootReferenceKind (before.1.1.roots reference)) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((buildServiceH setup codec credential view failure allocation erased helper writer control reference initial).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceCompletion.fromInitialSource
        (RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins setup codec)
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativePlatformSourceBuild.write helper)
        (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential))
        (RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePlatformSourceBuild.encode writer) control
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native
          (sourceRoots setup.source root before.1.1) reference initial))).run
          (projW setup.source root before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.completion_source, local_work_bind]
  simp only [buildServiceH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program,
    StateT.run_bind, simulateQ_bind, map_bind]
  rw [← server_schedule_byte_source setup codec root (reference, initial) before kind]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  simp only [Prod.map_def, id_eq]
  cases actual.1 with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
        RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
        local_work_pure, StateT.run_pure, simulateQ_pure, map_pure]
  | ok value => cases value with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
          local_work_pure, StateT.run_pure, simulateQ_pure, map_pure]
    | Ok pending =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
          RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful]
        exact completion_suffix_source setup codec credential view failure allocation erased helper writer root control pending actual.2

/-- The actual consumed-token witness supplies the internal root constructor before the entire Server service, with no caller completion equation. -/
theorem build_service_taken_source (root : PqxdhSecretInputKdf.RootOutput) (token : Nat)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (taken : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token before.1.1.server).1 = some ready) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((buildServiceH setup codec credential view failure allocation erased helper writer control ready.reference initial).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceCompletion.fromInitialSource
        (RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins setup codec)
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativePlatformSourceBuild.write helper)
        (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential))
        (RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePlatformSourceBuild.encode writer) control
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native
          (sourceRoots setup.source root before.1.1) ready.reference initial))).run
          (projW setup.source root before) :=
  build_service_source setup codec credential view failure allocation erased helper writer root control ready.reference initial before
    (taken_root_known setup.hmac token before prior ready taken).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_service_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_service_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_service_taken_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_service_taken_source
