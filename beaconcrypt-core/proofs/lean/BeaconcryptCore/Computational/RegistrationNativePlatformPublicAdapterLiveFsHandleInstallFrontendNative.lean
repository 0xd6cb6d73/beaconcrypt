-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallGates
/-! The root-reference frontend is restored only at its actual initial/final source boundary. The original full native Build retains the reached Local World, platform, provider and root-cache suffix when the independently consumed frontend is rejoined. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Rejoin the returned local root-reference frontend onto the complete reached byte environment. -/
noncomputable def withByteFrontend
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateB n source P KemSK) : StateB n source P KemSK :=
  ((({before.1.1.1 with server := RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.restore roots front before.1.1.1.server.world}, before.1.1.2), before.1.2), before.2)

/-- The literal original native Server program retains every other complete Word coordinate and its reached platform state. -/
noncomputable def byteServerWork {Value : Type}
    (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value) :
    StateT (StateB n source P KemSK) ProbComp Value := fun before =>
  (fun result => (result.1.1,
    ((({before.1.1.1 with server := result.1.2}, result.2), before.1.2), before.2))) <$>
    ((work.run before.1.1.1.server).run before.1.1.2)

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

variable {E I KemSK' Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK') (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable [primitives : AdapterSealPrimitive.Operations]

/-- The complete original reference frontend and its final reached-state rejoin realize the literal native Build, including take, cancellation and every dynamic failure. -/
theorem frontend_native_source
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateB n source P KemSK) :
    (fun actual => (actual.1.1, withByteFrontend roots actual.1.2 actual.2)) <$>
      (byteLocalWork ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
        (StateT.lift reserve)
        (fun keyId => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent keyId))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service roots
          (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
            (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
            (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased) sign helper writer))
        handle application).run front)).run before =
      (byteServerWork (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins
        setup codec view failure allocation erased reserve sign helper writer handle application)).run
          (withByteFrontend roots front before) := by
  have compared := RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.native_build_source
    RegistrationNativePlatformMldsaProgram.coins roots setup codec view failure allocation erased reserve sign helper writer
    handle application front before.1.1.1.server.world
  have joint := congrArg (fun work => (fun actual => (actual.1.1,
    ((({before.1.1.1 with server := actual.1.2}, actual.2), before.1.2), before.2))) <$> work.run before.1.1.2) compared
  simp only [map_apply, Functor.map_map, Prod.map_def, id_eq, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.output,
    byteLocalWork, byteServerWork, StateT.run, withByteFrontend] at joint ⊢
  convert joint using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.withByteFrontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.withByteFrontend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteServerWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteServerWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_native_source
