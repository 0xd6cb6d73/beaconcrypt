-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallFrontendComplete
/-! The complete actual Server frontend takes its token before cancellation and every admission gate. The captured reference kind follows from the original live-token invariant, while the consumed local frontend remains separate until the final reached-state rejoin. -/open CoreModels Aeneas OracleComp OracleSpec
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
variable (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The literal original source reference frontend retains its full configured native completion and platform handlers. -/
noncomputable def sourceFrontend
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (token : Nat) (application : Option (Slice U8)) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
      (RustM (Option (U64 × alloc.vec.Vec U8))) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
    (StateT.lift reserve)
    (fun key => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent key))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service roots
      (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativeMldsa.owned source credential) helper writer)) token application

/-- The complete actual body retains every taken-token branch and full projected state, deriving its only root-constructor fact from the incoming actual invariant. -/
theorem build_body_source (root : PqxdhSecretInputKdf.RootOutput)
    (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (prior : InvW setup.hmac before) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
        (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        (buildServiceH setup codec credential view failure allocation erased helper writer) token application).run
          (frontendPartH before.1.1.server)).run before) =
      (byteLocalWork ((sourceFrontend setup codec credential view failure allocation erased reserve helper writer
        (sourceRoots setup.source root before.1.1) token application).run (frontendPartH before.1.1.server))).run
          (projW setup.source root before) := by
  simp only [sourceFrontend, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases chosen : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token (frontendPartH before.1.1.server) with
  | mk selected current =>
      cases selected with
      | none =>
          simp only [local_work_pure, StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
      | some ready =>
          have originalTake : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token before.1.1.server).1 = some ready := by
            have same := congrArg Prod.fst (take_frontend token before.1.1.server)
            simpa only [Prod.map_def, id_eq, chosen] using same
          cases application with
          | none =>
              simp only [local_work_pure, StateT.run_pure, simulateQ_pure, map_pure, Prod.map_def, id_eq]
          | some application =>
              exact complete_body_source setup codec credential view failure allocation erased reserve helper writer
                root ready application current before
                (taken_root_known setup.hmac token before prior ready originalTake).2

/-- Every actual body outcome preserves the persistent reference fields; its separately returned local token slot is committed only afterwards. -/
theorem build_body_frame (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (result : (RustM (Option (U64 × alloc.vec.Vec U8)) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × StateH n source P KemSK)
    (supported : result ∈ support
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
        (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        (buildServiceH setup codec credential view failure allocation erased helper writer) token application).run
          (frontendPartH before.1.1.server)).run before)) : ReferenceFrame before result.2 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at supported
  cases chosen : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token (frontendPartH before.1.1.server) with
  | mk selected current =>
      cases selected with
      | none =>
          simp only [chosen, StateT.run_pure, mem_support_pure_iff] at supported
          cases supported
          exact referenceFrame_refl before
      | some ready =>
          cases application with
          | none =>
              simp only [chosen, StateT.run_pure, mem_support_pure_iff] at supported
              cases supported
              exact referenceFrame_refl before
          | some application =>
              simp only [chosen] at supported
              exact complete_body_frame setup codec credential view failure allocation erased reserve helper writer
                ready application current before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sourceFrontend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_body_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_body_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_body_frame
