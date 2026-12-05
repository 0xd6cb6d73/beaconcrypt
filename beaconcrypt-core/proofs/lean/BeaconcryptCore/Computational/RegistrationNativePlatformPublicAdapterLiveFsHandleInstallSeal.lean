-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallLifts
/-! The actual extracted seal program, detached primitive errors, source hash callback and reached seal marker preserve the complete original Local and platform state. Allocation and AEAD failure remain in the same source order. -/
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
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))

omit primitives in
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := by
  simpa only [StateT.run, Prod.map_def, id_eq] using StateT.run_map f work before

private theorem aead_map (plaintext : Slice U8) (associated : core.option.Option (Slice U8))
    (nonce : primitives.Nonce) (key : primitives.Key) :
    RegistrationNativePlatformSourceSeal.aead (n := n) (m := StateT P ProbComp) (Auxiliary := RegistrationServerRoleBackend.State)
      RegistrationNativePlatformMldsaProgram.coins setup codec view failure plaintext associated nonce key =
      (fun reply => .ok (RegistrationNativePlatformSourceSeal.detached failure reply)) <$>
        RegistrationNativePlatformServerCompletion.liftNative RegistrationNativePlatformMldsaProgram.coins
          (RegistrationWorldRecords.record setup codec
            (.inr (.inl (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key)))) := by
  funext before platform
  simp only [RegistrationNativePlatformSourceSeal.aead, RegistrationNativePlatformServerCompletion.liftNative,
    map_apply, StateT.run, RegistrationNativePlatformMldsaProgram.lift_coins]
  rfl

/-- Both actual sealing leaves are the literal original allocation and AEAD source handlers under the full Local/platform lens. -/
theorem seal_handler_source (root : PqxdhSecretInputKdf.RootOutput)
    (query : (AdapterSealNative.Spec E).Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((sealHandlerH setup codec view failure allocation query).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceSeal.handler
        RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation query)).run
          (projW setup.source root before) := by
  cases query with
  | reserve bytes capacity =>
      exact platform_source setup.source root (RegistrationNativePlatformSourceSeal.reserve allocation bytes capacity) before
  | aead plaintext associated nonce key =>
      simp only [RegistrationNativePlatformSourceSeal.handler, aead_map, local_work_map]
      rw [← byte_primitive_native]
      have same := congrArg (fun actual =>
        Prod.map (fun reply => RustM.ok (RegistrationNativePlatformSourceSeal.detached failure reply)) id <$> actual)
        (primitive_source setup codec root
          (.inr (.inl (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key))) before)
      simp only [sealHandlerH, bind_pure_comp, map_apply, StateT.run, simulateQ_map,
        Functor.map_map, Prod.map_def, id_eq] at same ⊢
      convert same using 1; rfl

/-- Every branch of the unchanged extracted seal program retains its exact reply and complete reached original state. -/
theorem seal_program_source {Value : Type} (root : PqxdhSecretInputKdf.RootOutput)
    (work : OracleComp (AdapterSealNative.Spec E) Value) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((simulateQ (sealHandlerH setup codec view failure allocation) work).run before) =
      (byteLocalWork (simulateQ (RegistrationNativePlatformSourceSeal.handler
        RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation) work)).run
          (projW setup.source root before) := by
  rw [local_work_simulate, QueryImpl.simulateQ_mapStateTBase_run]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (projW setup.source root)
    (seal_handler_source setup codec view failure allocation root) work before

omit primitives in
private theorem marker_local (kind : RegistrationWorldAgreement.RecordCall) :
    (byteLocalWork (modify fun before => {before with recordRequests := before.recordRequests ++ [kind]}) :
      StateT (StateB n source P KemSK) ProbComp Unit) = byteRecordKind kind false := by
  rfl

/-- Sealing keeps the complete extracted executor outcome before appending the original reached source seal marker. -/
theorem sealing_source (root : PqxdhSecretInputKdf.RootOutput)
    (request : record_effects.AeadSealRequest) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((sealingH setup codec view failure allocation request).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceSeal.sealing
        RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation request)).run
          (projW setup.source root before) := by
  simp only [RegistrationNativePlatformSourceSeal.sealing, local_work_bind, local_work_pure, marker_local,
    sealingH, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, map_bind]
  rw [← seal_program_source setup codec view failure allocation root (AdapterSealNative.execute E request) before]
  simp only [bind_map_left]
  apply bind_congr
  intro actual
  have same := congrArg (fun work => Prod.map (fun _ => actual.1) id <$> work)
    (record_kind_source setup.source root .seal false actual.2)
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map_def, id_eq, RegistrationWorldAgreement.recordCall] using same

omit primitives in
/-- Hashing retains its actual source record result and caller-owned erased transcript, with every reached state coordinate unchanged by the reply map. -/
theorem record_hash_source (root : PqxdhSecretInputKdf.RootOutput)
    (erased transcript : commitment.CommitmentTranscript) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((recordHashH setup codec erased transcript).run before) =
      (byteLocalWork (RegistrationNativePlatformSourceSeal.hash
        RegistrationNativePlatformMldsaProgram.coins setup codec erased transcript)).run
          (projW setup.source root before) := by
  simp only [RegistrationNativePlatformSourceSeal.hash, local_work_bind, local_work_pure]
  rw [← byte_records_native]
  have same := congrArg (fun actual => Prod.map (fun reply => RustM.ok (reply, erased)) id <$> actual)
    (record_callbacks_source setup codec root (.hash transcript) before)
  simp only [recordHashH, bind_pure_comp, map_apply, StateT.run, simulateQ_map,
    Prod.map_def, id_eq, Functor.map_map] at same ⊢
  convert same using 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.seal_handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.seal_handler_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.seal_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.seal_program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.sealing_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_hash_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.record_hash_source
