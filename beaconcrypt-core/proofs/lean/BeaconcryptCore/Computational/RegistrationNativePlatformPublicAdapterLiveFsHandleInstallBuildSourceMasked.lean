-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildRejoin
/-! The complete actual Server Build restores the original native source after its literal opening mask. All body outcomes retain the fresh reached World, platform, provider, immutable reads and root-cache suffix at the final frontend rejoin. -/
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
variable (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The complete actual Build equals the original complete native Build at its actual entrance-masked source state and final mask, with only the original invariant as an input condition. -/
theorem build_source_masked (root : PqxdhSecretInputKdf.RootOutput)
    (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (prior : InvW setup.hmac before) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((buildH setup codec credential view failure allocation erased reserve helper writer token application).run before) =
      Prod.map id byteMask <$>
        (byteServerWork (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
          setup codec view failure allocation erased reserve (RegistrationNativeMldsa.owned source credential)
          helper writer token application)).run
            (projW setup.source root ((maskNativeH before.1.1, before.1.2), before.2)) := by
  let entered : StateH n source P KemSK := ((maskNativeH before.1.1, before.1.2), before.2)
  let roots := sourceRoots setup.source root entered.1.1
  let front := frontendPartH entered.1.1.server
  have body := build_body_source setup codec credential view failure allocation erased reserve helper writer root token application entered
    (inv_mask setup.hmac before prior)
  have joined := congrArg (fun work => (fun actual =>
    (actual.1.1, byteMask (withByteFrontend roots actual.1.2 actual.2))) <$> work) body
  have native := frontend_native_source setup codec roots view failure allocation erased reserve
    (RegistrationNativeMldsa.owned source credential) helper writer token application front (projW setup.source root entered)
  have starting : withByteFrontend roots front (projW setup.source root entered) = projW setup.source root entered :=
    starting_frontend_source setup.source root entered
  rw [starting] at native
  have masked := congrArg (fun work => Prod.map id byteMask <$> work) native
  simp only [sourceFrontend, Functor.map_map, Prod.map_def, id_eq] at joined masked
  have complete := joined.trans masked
  rw [build_run, simulateQ_map, Functor.map_map]
  calc
    _ = (fun actual => (actual.1.1, byteMask (withByteFrontend roots actual.1.2
        (projW setup.source root actual.2)))) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
          (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build adHashH pinSelectionH
            (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
            (buildServiceH setup codec credential view failure allocation erased helper writer) token application).run front).run entered) := by
      apply PqxdhDeploymentEnvironmentReal.map_congr_support
      intro actual supported
      have frame := build_body_frame setup codec credential view failure allocation erased reserve helper writer token application entered actual
        (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)
      have same := frame_source_roots setup.source root entered actual.2 frame
      simp only [Prod.map_def, id_eq, rejoin_frontend_source, same]
      rfl
    _ = _ := complete

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_source_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_source_masked
