-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallLocalWork
/-! Concrete external platform effects and original native record operations retain the entire surrounding Word carrier. The source lift forwards the actual reached platform and environment without an extra callback realization premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

/-- Source result maps retain precisely the platform, environment and outside Word coordinates reached by their input program. -/
theorem local_work_map {Value Next : Type} (f : Value → Next)
    (work : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) Value) :
    (byteLocalWork (f <$> work) : StateT (StateB n source P KemSK) ProbComp Next) =
      f <$> byteLocalWork work := by
  simp only [map_eq_bind_pure_comp, Function.comp_def, local_work_bind, local_work_pure]

/-- The actual platform lens performs the identical external program and retains the complete source environment and Word suffix. -/
theorem platform_source {Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (work : StateT P ProbComp Value)
    (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((platformWorkH work).run before) =
      (byteLocalWork (StateT.lift work)).run (projW crypto root before) := by
  simp only [platformWorkH, nativeWorkH, StateT.run, simulateQ_map, coins_eval,
    Functor.map_map, byteLocalWork, lift_apply, projW, renderWord, Prod.map_def, id_eq,
    map_apply, renderNative]

variable {I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The checked byte primitive is the literal original native World record operation through the complete Local/platform lens. -/
theorem byte_primitive_native (query : RawCtxMixedOwner.NativeSpec.Domain) :
    bytePrimitive (n := n) (source := source) (P := P) setup codec query =
      byteLocalWork (RegistrationNativePlatformServerCompletion.liftNative
        RegistrationNativePlatformMldsaProgram.coins (RegistrationWorldRecords.record setup codec query)) := by
  rw [byte_native_local]
  exact byte_shared_environment setup codec (.inr query)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.platform_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.platform_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_primitive_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_primitive_native
