-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildBody
/-! The actual Server frontend rejoins its returned local state onto the fresh reached native World and platform, then applies the original mask. The root interpretation is restored only at this mathematical source boundary. -/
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
/-- Rejoin local frontend fields onto the actual reached native state and retain the original final mask. -/
noncomputable def rejoinFrontendH
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) : StateH n source P KemSK :=
  ((maskNativeH {before.1.1 with server := withFrontendH before.1.1.server front}, before.1.2), before.2)

/-- Complete source rendering keeps the fresh reached World, platform, provider and immutable root history at frontend rejoin. -/
theorem rejoin_frontend_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) :
    projW crypto root (rejoinFrontendH front before) =
      byteMask (withByteFrontend (sourceRoots crypto root before.1.1) front (projW crypto root before)) := by
  simp only [rejoinFrontendH, projW, renderWord, withByteFrontend]
  rfl

/-- Restoring the starting local frontend changes no field of its complete projected byte state. -/
theorem starting_frontend_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (before : StateH n source P KemSK) :
    withByteFrontend (sourceRoots crypto root before.1.1) (frontendPartH before.1.1.server)
      (projW crypto root before) = projW crypto root before := by
  rfl

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual Build performs its opening mask, full token-taking body, then fresh-current rejoin and final mask on every outcome. -/
theorem build_run (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK) :
    (buildH setup codec credential view failure allocation erased reserve helper writer token application).run before =
      (fun actual => (actual.1.1, rejoinFrontendH actual.1.2 actual.2)) <$>
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
        (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        (buildServiceH setup codec credential view failure allocation erased helper writer) token application).run
          (frontendPartH (maskNativeH before.1.1).server)).run
        ((maskNativeH before.1.1, before.1.2), before.2) := by
  simp only [buildH, frontendWorkH, StateT.run_bind, StateT.run_map, get_native_run, put_native_run,
    pure_bind, map_pure, bind_pure_comp]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinFrontendH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoinFrontendH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.rejoin_frontend_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.starting_frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.starting_frontend_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_run
