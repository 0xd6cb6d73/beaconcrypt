-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform
/-! A supported native SDK Build has the same reference-token and actual World source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (State)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource (restore output adHash pin service)
variable {Platform : Type} {n : Nat}

open BeaconcryptCore.Refinement
variable {E J KemSK Reader ResponseType : Type} {base : OracleSpec J}
variable [primitive : AdapterSealPrimitive.Operations]

/-- The concrete native Build source has the same exact supported reference execution and World. -/
theorem native_build_source
    (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader ResponseType)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp)) (erased : commitment.CommitmentTranscript)
    (reserve : StateT Platform ProbComp Bool) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (front : State) (world : RegistrationServerRootCompiler.Local n)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo front)
    (platform : Platform)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Reply (alloc.vec.Vec U8) × RegistrationServerFrontendCompiler.State n) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reserve sign helper writer handle application).run (restore roots front world)).run platform)) :
    ∃ actual, actual ∈ support ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build (adHash coins) (pin coins)
        (StateT.lift reserve) (fun keyId => RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId))
        (service roots (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
          (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
          (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer)) handle application).run front).run world).run platform) ∧
      result = (output roots actual.1, actual.2) ∧
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo actual.1.1.2 := by
  have source := RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.native_build_source coins roots setup codec view failure allocation erased reserve sign helper writer handle application front world
  have sourceRun := congrArg (fun work => work.run platform) source
  simp only [StateT.run_map] at sourceRun
  rw [← sourceRun, support_map, Set.mem_image] at supported
  obtain ⟨actual, called, same⟩ := supported
  refine ⟨actual, called, same.symm, ?_⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildFramePlatform.build_referenced memo
    (adHash coins) (pin coins) (StateT.lift reserve)
    (fun keyId => RegistrationNativePlatformServerCompletion.capability coins (.peerPresent keyId))
    (service roots (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
      (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer))
    handle application front world platform actual prior called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform.native_build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBuildPlatform.native_build_source
