-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallFrontendReference
/-! The actual full Server service preserves the root-reference coordinates while retaining its reached World, platform, markers and signing attempts. Concrete schedule and suffix frames discharge this preservation internally. -/open CoreModels Aeneas OracleComp OracleSpec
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

/-- The complete actual dynamic Server service preserves private reference fields through all schedule and publication outcomes. -/
theorem build_service_frame (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support
      ((buildServiceH setup codec credential view failure allocation erased helper writer control reference initial).run before)) :
    ReferenceFrame before result.2 := by
  simp only [buildServiceH, RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program,
    StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨scheduled, firstSupport, rest⟩ := supported
  have first := server_schedule_frame setup.source (reference, initial) before scheduled firstSupport
  cases prepared : scheduled.1 with
  | fail error | div =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
        prepared, StateT.run_pure, mem_support_pure_iff] at rest
      cases rest
      exact first
  | ok value => cases value with
    | Err previous =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
          prepared, StateT.run_pure, mem_support_pure_iff] at rest
        cases rest
        exact first
    | Ok pending =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult, prepared] at rest
        exact referenceFrame_trans before scheduled.2 result.2 first
          (completion_suffix_frame setup codec credential view failure allocation erased helper writer
            control pending scheduled.2 result rest)

omit primitives in
/-- A concrete private reference frame keeps the exact mathematical root interpretation at every reached prefix state. -/
theorem frame_source_roots (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before after : StateH n source P KemSK)
    (frame : ReferenceFrame before after) :
    sourceRoots crypto root after.1.1 = sourceRoots crypto root before.1.1 := by
  exact congrArg (fun refs => fun key =>
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (refs key)).bytes) frame.roots

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_service_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_service_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frame_source_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frame_source_roots
