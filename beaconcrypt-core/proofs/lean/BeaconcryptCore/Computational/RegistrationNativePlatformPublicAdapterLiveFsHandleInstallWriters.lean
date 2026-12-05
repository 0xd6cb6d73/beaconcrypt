-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSeal
/-! Actual extracted record and response writers run the configured external platform callbacks and retain all their outcomes. Record writing appends the original marker after the actual result; response encoding adds no extra marker. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem modify_apply {S : Type} {m : Type → Type} [Monad m]
    (f : S → S) (before : S) :
    (modify f : StateT S m Unit) before = pure ((), f before) := rfl
private theorem lift_pure {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (value : A) :
    (StateT.lift (pure value) : StateT S m A) = pure value := by
  funext before
  simp only [lift_apply, map_pure]
  rfl
private theorem lift_bind {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (next : A → m B) :
    (StateT.lift (work >>= next) : StateT S m B) =
      (StateT.lift work >>= fun value => StateT.lift (next value)) := by
  funext before
  simp only [bind_apply, lift_apply, map_bind, bind_map_left]

private theorem lift_simulate {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec Value) :
    (StateT.lift (simulateQ impl work) : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) Value) =
      simulateQ (fun query => StateT.lift (impl query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, lift_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, lift_bind, ih]

/-- Every configured external callback AST runs in the same platform state and leaves the original native and Word coordinates intact. -/
theorem platform_program_source {J Value : Type} {spec : OracleSpec J}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (impl : QueryImpl spec (StateT P ProbComp)) (work : OracleComp spec Value)
    (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((simulateQ (fun query => platformWorkH (impl query)) work).run before) =
      (byteLocalWork (StateT.lift (simulateQ impl work))).run (projW crypto root before) := by
  rw [lift_simulate, local_work_simulate, QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (projW crypto root)
    (fun query => platform_source crypto root (impl query)) work before

private theorem marker_local (kind : RegistrationWorldAgreement.RecordCall) :
    (byteLocalWork (modify fun before => {before with recordRequests := before.recordRequests ++ [kind]}) :
      StateT (StateB n source P KemSK) ProbComp Unit) = byteRecordKind kind false := rfl

private theorem write_local
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) :
    RegistrationNativePlatformSourceBuild.write (n := n) helper request = (do
      let reply ← StateT.lift (RegistrationNativePlatformSourceCompletion.writeWith helper request)
      modify fun before => {before with recordRequests := before.recordRequests ++ [.write]}
      pure reply) := by
  funext before platform
  simp only [RegistrationNativePlatformSourceBuild.write, bind_apply, lift_apply,
    modify_apply, map_apply, Functor.map_map, map_pure, pure_apply, bind_pure_comp,
    RegistrationWorldAgreement.recordCall, Prod.map_def, id_eq]

/-- The extracted record writer forwards every actual callback result before its chronological source marker. -/
theorem write_record_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((writeRecordH helper request).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceBuild.write helper request)).run (projW crypto root before) := by
  have compared :=  platform_program_source crypto root helper
    (AdapterRecordNativeWriter.borrow <$>
      (AdapterRecordHelperRouting.route (E := E) (m := AdapterRecordHelperRequestMonad.Program E) request).run) before
  simp only [simulateQ_map] at compared
  simp only [write_local, local_work_bind, local_work_pure, marker_local,
    writeRecordH, RegistrationNativePlatformSourceCompletion.writeWith,
    StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, map_bind]
  rw [← compared]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  have same := congrArg (fun work => Prod.map (fun _ => actual.1) id <$> work)
    (record_kind_source crypto root .write false actual.2)
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map_def, id_eq] using same

/-- The original response encoder runs its exact configured writer AST and retains the reached platform without a new marker. -/
theorem encode_response_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : StateH n source P KemSK) :
    Prod.map id (projW crypto root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      ((encodeResponseH writer view).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceBuild.encode writer view)).run (projW crypto root before) := by
  exact platform_program_source crypto root writer
    (AdapterRegistrationWriterRequestExtraction.encodeResponse
      (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
      (RegistrationNativePlatformWriter.responsePacket view)).run before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.platform_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.platform_program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.write_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.write_record_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.encode_response_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.encode_response_source
