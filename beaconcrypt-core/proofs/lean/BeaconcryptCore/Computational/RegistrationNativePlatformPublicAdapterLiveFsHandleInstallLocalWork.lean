-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallEnvironment
/-! The original Local and platform state layers are embedded together in the complete byte Word carrier. The lens preserves every unrelated frontend/provider/receipt/root-cache field and transports the actual native callback interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Original environment and platform work retains the complete other Word coordinates at the same concrete source boundary. -/
noncomputable def byteLocalWork {Value : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) Value) :
    StateT (StateB n source P KemSK) ProbComp Value := fun before =>
  (fun result => (result.1.1,
    ((({before.1.1.1 with server := {before.1.1.1.server with world := result.1.2}}, result.2), before.1.2), before.2))) <$>
    ((work.run before.1.1.1.server.world).run before.1.1.2)

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

/-- Pure source results preserve every local, platform and Word field. -/
theorem local_work_pure {Value : Type} (value : Value) :
    (byteLocalWork (pure value) : StateT (StateB n source P KemSK) ProbComp Value) = pure value := by
  funext before
  rfl

/-- The exact environment/platform lens composes source continuations through their actual reached states. -/
theorem local_work_bind {Value Next : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) Value)
    (next : Value → StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) Next) :
    (byteLocalWork (work >>= next) : StateT (StateB n source P KemSK) ProbComp Next) =
      (byteLocalWork work >>= fun value => byteLocalWork (next value)) := by
  funext before
  simp only [byteLocalWork, StateT.run, bind_apply, map_bind, bind_map_left]

/-- Arbitrary original callback ASTs execute unchanged inside the same complete environment/platform lens. -/
theorem local_work_simulate {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp)))
    (work : OracleComp spec Value) :
    (byteLocalWork (simulateQ impl work) : StateT (StateB n source P KemSK) ProbComp Value) =
      simulateQ (fun query => byteLocalWork (impl query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact local_work_pure value
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, local_work_bind, ih]

/-- The original native coin lift forwards the identical computation and retains the supplied platform state. -/
theorem byte_native_local {Value : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) ProbComp Value) :
    (byteLocalWork (RegistrationNativePlatformServerCompletion.liftNative
      RegistrationNativePlatformMldsaProgram.coins work) : StateT (StateB n source P KemSK) ProbComp Value) =
      byteEnvironmentWork work := by
  funext before
  simp only [byteLocalWork, RegistrationNativePlatformServerCompletion.liftNative, StateT.run,
    RegistrationNativePlatformMldsaProgram.lift_coins, lift_apply, Functor.map_map, byteEnvironmentWork]
  rfl

variable {I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The checked byte record callbacks are the literal original native/platform record interpreter, retaining all other Word fields. -/
theorem byte_records_native (query : RegistrationRecordPrimitives.Spec.Domain) :
    byteRecordCallbacks (n := n) (source := source) (P := P) setup codec query =
      byteLocalWork (RegistrationNativePlatformServerCompletion.records
        RegistrationNativePlatformMldsaProgram.coins setup codec query) := by
  rw [RegistrationNativePlatformServerCompletion.records, byte_native_local]
  exact byte_record_environment setup codec query

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteLocalWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteLocalWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.local_work_simulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_native_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_native_local
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_records_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_records_native
