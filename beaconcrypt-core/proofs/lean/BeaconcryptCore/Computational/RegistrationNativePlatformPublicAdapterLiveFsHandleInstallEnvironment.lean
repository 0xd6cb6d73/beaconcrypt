-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallRecords
/-! The original Local environment lens retains the entire native/frontend, provider, immutable receipt, platform and pin-root suffix around shared record programs. Concrete source handlers use this lens without a caller realization law. -/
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

private def getEnv (before : StateB n source P KemSK) : RegistrationServerRootCompiler.Local n :=
  before.1.1.1.server.world
private def setEnv (before : StateB n source P KemSK) (after : RegistrationServerRootCompiler.Local n) : StateB n source P KemSK :=
  ((({before.1.1.1 with server := {before.1.1.1.server with world := after}}, before.1.1.2), before.1.2), before.2)

/-- An original full Local program changes precisely that environment inside the complete byte Word carrier. -/
noncomputable def byteEnvironmentWork {Value : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) ProbComp Value) :
    StateT (StateB n source P KemSK) ProbComp Value := fun before =>
  (fun result => (result.1, setEnv before result.2)) <$> work.run (getEnv before)

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl

private theorem environment_pure {Value : Type} (value : Value) :
    (byteEnvironmentWork (pure value) : StateT (StateB n source P KemSK) ProbComp Value) = pure value := by
  funext before
  simp only [byteEnvironmentWork, StateT.run_pure, map_pure]
  rfl

private theorem environment_bind {Value Next : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) ProbComp Value)
    (next : Value → StateT (RegistrationServerRootCompiler.Local n) ProbComp Next) :
    (byteEnvironmentWork (work >>= next) : StateT (StateB n source P KemSK) ProbComp Next) =
      byteEnvironmentWork work >>= fun value => byteEnvironmentWork (next value) := by
  funext before
  simp only [byteEnvironmentWork, StateT.run, bind_apply, map_bind, bind_map_left]
  apply bind_congr
  intro actual
  rfl

private theorem environment_simulate {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT (RegistrationServerRootCompiler.Local n) ProbComp))
    (work : OracleComp spec Value) :
    (byteEnvironmentWork (simulateQ impl work) : StateT (StateB n source P KemSK) ProbComp Value) =
      simulateQ (fun query => byteEnvironmentWork (impl query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact environment_pure value
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, environment_bind, ih]

variable {I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The checked byte shared service is the literal original World shared handler under the complete environment lens. -/
theorem byte_shared_environment (query : MldsaSharedNative.Spec.Domain) :
    byteShared (n := n) (source := source) (P := P) setup codec query =
      byteEnvironmentWork (RegistrationWorldRecords.shared setup codec query) := by
  funext before
  cases query with
  | inl query =>
      simp only [byteShared, byteWorld, byteEnvironmentWork, RegistrationWorldRecords.shared,
        StateT.run, getEnv, setEnv, Functor.map_map]
  | inr query =>
      simp only [byteShared, bytePrimitive, byteEnvironmentWork, RegistrationWorldRecords.shared,
        RegistrationWorldRecords.record, StateT.run, getEnv, setEnv, Functor.map_map]

/-- Every unchanged shared callback program equals the literal original program inside its complete environment lens. -/
theorem byte_shared_program_environment {Value : Type} (work : OracleComp MldsaSharedNative.Spec Value) :
    simulateQ (byteShared (n := n) (source := source) (P := P) setup codec) work =
      byteEnvironmentWork (simulateQ (RegistrationWorldRecords.shared setup codec) work) := by
  rw [environment_simulate]
  congr 1
  funext query
  exact byte_shared_environment setup codec query


private theorem shared_records (query : MldsaSharedNative.Spec.Domain)
    (before : RegistrationServerRootCompiler.Local n)
    (result : MldsaSharedNative.Spec.Range query × RegistrationServerRootCompiler.Local n)
    (supported : result ∈ support ((RegistrationWorldRecords.shared setup codec query).run before)) :
    result.2.recordRequests = before.recordRequests := by
  cases query with
  | inl query =>
      simp only [RegistrationWorldRecords.shared, StateT.run, support_map] at supported
      obtain ⟨actual, _first, rfl⟩ := supported
      rfl
  | inr query =>
      simp only [RegistrationWorldRecords.shared, RegistrationWorldRecords.record, StateT.run, support_map] at supported
      obtain ⟨actual, _first, rfl⟩ := supported
      rfl

private theorem shared_program_records {Value : Type} (work : OracleComp MldsaSharedNative.Spec Value)
    (before : RegistrationServerRootCompiler.Local n)
    (result : Value × RegistrationServerRootCompiler.Local n)
    (supported : result ∈ support ((simulateQ (RegistrationWorldRecords.shared setup codec) work).run before)) :
    result.2.recordRequests = before.recordRequests := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact (ih actual.1 actual.2 rest).trans (shared_records setup codec query before actual first)

private theorem modify_apply {S : Type} {m : Type → Type} [Monad m] (update : S → S) (before : S) :
    (modify update : StateT S m Unit) before = pure ((), update before) := rfl
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem record_implementation (query : RegistrationRecordPrimitives.Spec.Domain) :
    (do
      let reply ← simulateQ (RegistrationWorldRecords.shared setup codec) (RegistrationRecordPrimitives.callbacks setup.source query)
      modify fun (before : RegistrationServerRootCompiler.Local n) =>
        {before with recordRequests := before.recordRequests ++ [RegistrationWorldAgreement.recordCall query]}
      pure reply) = RegistrationWorldRecords.handler setup codec query := by
  funext before
  simp only [RegistrationWorldRecords.handler, StateT.run, bind_apply, map_apply, modify_apply, map_pure, bind_pure_comp]
  apply PqxdhDeploymentEnvironmentReal.map_congr_support
  intro actual supported
  rw [shared_program_records setup codec (RegistrationRecordPrimitives.callbacks setup.source query) before actual supported]
  rfl

/-- The byte record marker is the literal original Local marker update with every outside field retained. -/
theorem byte_record_kind_environment (kind : RegistrationWorldAgreement.RecordCall) :
    byteRecordKind (n := n) (source := source) (P := P) (KemSK := KemSK) kind false =
      byteEnvironmentWork (modify fun (before : RegistrationServerRootCompiler.Local n) =>
        {before with recordRequests := before.recordRequests ++ [kind]}) := by
  funext before
  rfl

/-- The checked byte record callback is exactly the original World record handler under the complete native environment lens. -/
theorem byte_record_environment (query : RegistrationRecordPrimitives.Spec.Domain) :
    byteRecordCallbacks (n := n) (source := source) (P := P) setup codec query =
      byteEnvironmentWork (RegistrationWorldRecords.handler setup codec query) := by
  rw [← record_implementation setup codec query]
  simp only [environment_bind, environment_pure]
  rw [← byte_shared_program_environment, ← byte_record_kind_environment]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteEnvironmentWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byteEnvironmentWork
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_shared_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_shared_environment
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_shared_program_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_shared_program_environment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_record_kind_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_record_kind_environment
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_record_environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.byte_record_environment
