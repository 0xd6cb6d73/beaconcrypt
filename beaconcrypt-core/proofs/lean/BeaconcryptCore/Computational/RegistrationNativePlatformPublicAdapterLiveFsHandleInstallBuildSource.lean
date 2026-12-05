-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBuildSourceMasked
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform
/-! The actual complete Build has the original source behavior from every incoming native state. The existing concrete uniform projection law removes the extra entrance mask after the same final mask, retaining every operational field and platform outcome. -/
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

omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

/-- The exact original source Build retains its full operational and platform result under the original uniform-only entrance mask. -/
theorem byte_build_mask_input (token : Nat) (application : Option (Slice U8)) (before : StateB n source P KemSK) :
    Prod.map id byteMask <$>
      (byteServerWork (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
        setup codec view failure allocation erased reserve (RegistrationNativeMldsa.owned source credential)
        helper writer token application)).run before =
      Prod.map id byteMask <$>
        (byteServerWork (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
          setup codec view failure allocation erased reserve (RegistrationNativeMldsa.owned source credential)
          helper writer token application)).run (byteMask before) := by
  have compared := RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.build_input setup codec view failure allocation
    erased reserve (RegistrationNativeMldsa.owned source credential) helper writer token application before.1.1.1.server
  have joint := congrArg (fun work => (fun actual => (actual.1.1,
    ((({before.1.1.1 with server := actual.1.2}, actual.2), before.1.2), before.2))) <$> work.run before.1.1.2) compared
  simp only [map_apply, Functor.map_map, Prod.map_def, id_eq, byteServerWork, StateT.run,
    byteMask, RegistrationNativeKemServerState.mask] at joint ⊢
  convert joint using 1

/-- The complete actual Build realizes the original full native source callback and final mask, including every failure and complete Word poststate, without a caller method equation. -/
theorem build_source (root : PqxdhSecretInputKdf.RootOutput)
    (token : Nat) (application : Option (Slice U8)) (before : StateH n source P KemSK)
    (prior : InvW setup.hmac before) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((buildH setup codec credential view failure allocation erased reserve helper writer token application).run before) =
      Prod.map id byteMask <$>
        (byteServerWork (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
          setup codec view failure allocation erased reserve (RegistrationNativeMldsa.owned source credential)
          helper writer token application)).run (projW setup.source root before) := by
  rw [build_source_masked setup codec credential view failure allocation erased reserve helper writer root token application before prior,
    word_mask_render]
  exact (byte_build_mask_input setup codec credential view failure allocation erased reserve helper writer token application
    (projW setup.source root before)).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_build_mask_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_build_mask_input
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.build_source
