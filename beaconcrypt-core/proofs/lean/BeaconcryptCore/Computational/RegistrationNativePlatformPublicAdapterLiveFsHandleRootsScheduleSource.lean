-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsScheduleRecords
/-! The internal Server root schedule uses the literal original two KDF callbacks with their original markers, complete counters and source pending capability. Root-kind coherence is derived from actual one-use token consumption by the surrounding stage. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete PqxdhRefinement
open BeaconcryptCore.Refinement BeaconcryptCore.Refinement.RegistrationRecords
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhSecretInputKdf (RootOutput)

private theorem initial_reply (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (chain : RatchetChain) :
    RawCtxSourceHkdf.initialResponse crypto.crypto ⟨chain.bytes, ratchet.INITIAL_RATCHET_INFO⟩ =
      RawCtxSelectedInitialConstructor.response64
        (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector chain)) := by
  simp only [RawCtxSourceHkdf.initialResponse, RawCtxSelectedInitialConstructor.response64,
    PqxdhServerAuthKeySchedule.initializer, RawCtxSelectedQueryTrace.rootVector, List.Vector.toList,
    PqxdhRefinement.absBytes_INITIAL_RATCHET_INFO]


variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The original source initial-record controller executes exactly its initial and ratchet markers and the same two supplied production replies. -/
theorem initial_records_run (chain : RatchetChain) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
      (recordCallbacksH (n := n) (source := source) (P := P) setup codec)
      ⟨initial.candidate, initial.binding, initial.application,
        PqxdhInitialRatchetComplementarity.serverPending chain.bytes⟩ =
      (do
        recordKindH .initialKdf false
        recordKindH .ratchetKdf true
        let halves := CellService.halves
          (PqxdhServerAuthKeySchedule.initializer setup.source (RawCtxSelectedQueryTrace.rootVector chain))
        pure (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
          (RawCtxSelectedInitialConstructor.response64 (halves .serverToBeacon ++ halves .beaconToServer))
          (RawCtxKdfRequestTable.fullResponse (PqxdhServerAuthKeySchedule.step setup.source (halves .serverToBeacon))))) := by
  let native : registration.ServerInitialKdf :=
    ⟨initial.candidate, initial.binding, initial.application,
      PqxdhInitialRatchetComplementarity.serverPending chain.bytes⟩
  let halves := CellService.halves
    (PqxdhServerAuthKeySchedule.initializer setup.source (RawCtxSelectedQueryTrace.rootVector chain))
  let left := halves .serverToBeacon
  let right := halves .beaconToServer
  have reconstructed : left ++ right =
      PqxdhServerAuthKeySchedule.initializer setup.source (RawCtxSelectedQueryTrace.rootVector chain) :=
    RawCtxSelectedInitialConstructor.split_reconstruct _
  obtain ⟨kernel, bound, next, kernelRun, _boundRun, _boundBytes, resumed,
    _state, _entry, _context, _sequence, requested, input, info⟩ :=
    server_kdf_prefix_refines native (RawCtxSelectedInitialConstructor.response64 (left ++ right))
  have kernel_shape : kernel.refined.send_chain = RawCtxFreshChainCut.concreteChain left := by
    have shape := RegistrationSeedErasure.initial_kernel native chain.bytes rfl left right
    simp only [kernelRun, ConcreteRatchetKernel.from_counters, RefinedRatchet.from_counters,
      ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
      empty_material_slots, bind_tc_ok, RustM.ok.injEq] at shape
    exact congrArg (fun actual => actual.refined.send_chain) shape
  have request : next.request = .ok (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain left)) := by
    rw [requested]
    congr 1
    exact congrArg₂ SymmetricRatchetKdfRequest.mk
      (input.trans (congrArg RatchetChain.bytes kernel_shape)) info
  have initial_request : native.request = .ok ⟨chain.bytes, ratchet.INITIAL_RATCHET_INFO⟩ := rfl
  have initial_response := initial_reply setup.source chain
  rw [← reconstructed] at initial_response
  have address : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest
      (RawCtxFreshChainCut.concreteChain left)) =
      PqxdhJointKdfGame.FixedHkdfDomain.ratchet.address left.toList :=
    PqxdhLaterParentAlias.target_address left
  have ratchet_response : RawCtxSourceHkdf.response setup.source.crypto
      (RawCtxChainSend.nativeRequest (RawCtxFreshChainCut.concreteChain left)) =
      RawCtxKdfRequestTable.fullResponse (PqxdhServerAuthKeySchedule.step setup.source left) := by
    rw [← RawCtxKdfRequestTable.fullResponse_source, address]
    rfl
  have erased := RegistrationBoundKeySchedule.root_unused native chain.bytes rfl
    (RawCtxSelectedInitialConstructor.response64 (left ++ right))
    (RawCtxKdfRequestTable.fullResponse (PqxdhServerAuthKeySchedule.step setup.source left))
  change RegistrationSeedErasure.selected native _ _ =
    RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial) _ _ at erased
  change RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
    (recordCallbacksH setup codec) native =
    (do recordKindH .initialKdf false; recordKindH .ratchetKdf true
        pure (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
          (RawCtxSelectedInitialConstructor.response64 (left ++ right))
          (RawCtxKdfRequestTable.fullResponse (PqxdhServerAuthKeySchedule.step setup.source left))))
  rw [← erased]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial,
    initial_request, RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueWith,
    record_initial_run, bind_map_left, initial_response, resumed,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.ratchet,
    request, record_ratchet_run, ratchet_response, RegistrationSeedErasure.selected, bind_tc_ok]



private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

private noncomputable def after_schedule (before : StateH n source P KemSK) : StateH n source P KemSK :=
  let current := before.1.1
  let world := current.server.world.world
  let charged := {world with primitive := ({world.primitive.1 with native := Function.update world.primitive.1.native RawCtxMixedOwner.CallKind.kdf (world.primitive.1.native .kdf + 1)}, world.primitive.2)}
  let environment := {current.server.world with
    recordRequests := current.server.world.recordRequests ++ [.initialKdf] ++ [.ratchetKdf],
    world := charged}
  (({current with server := {current.server with world := environment}}, before.1.2), before.2)

/-- The actual internal Server schedule restores the original concrete two-KDF source capability and retains its full reached state. -/
theorem server_schedule_source (root : RootOutput)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK) (kind : rootReferenceKind (before.1.1.roots request.1)) :
    Prod.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root))) id <$>
      simulateQ (CellService.worldZero setup.source root)
        ((serverScheduleH setup.source request).run before) =
      simulateQ (CellService.worldZero setup.source root)
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
          (recordCallbacksH setup codec)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native
            (sourceRoots setup.source root before.1.1) request.1 request.2)).run before) := by
  change _ = simulateQ (CellService.worldZero setup.source root)
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
      (recordCallbacksH setup codec)
      ⟨request.2.candidate, request.2.binding, request.2.application,
        PqxdhInitialRatchetComplementarity.serverPending
          (CellService.realize setup.source (CellService.ofRoot setup.source root) (before.1.1.roots request.1)).bytes⟩).run before)
  rw [initial_records_run]
  simp only [serverScheduleH, recordKindH, nativeWorkH, referenceHandleH,
    StateT.run, bind_apply, pure_apply, lift_apply,
    simulateQ_bind, simulateQ_pure, map_bind, bind_map_left, map_pure, pure_bind,
    Prod.map_def, id_eq, Bool.false_eq_true, ite_false, ite_true]
  have compared := congrArg (fun work => (fun reply => (reply, after_schedule before)) <$> work)
    (birth_pending_source setup.source root request.2 (before.1.1.roots request.1) kind)
  simp only [Functor.map_map, map_pure] at compared
  convert compared using 1
  simp only [map_eq_bind_pure_comp]
  apply bind_congr
  intro born
  cases born <;> rfl
  rfl



/-- An actually taken token supplies the root constructor required by its complete internal source schedule. -/
theorem server_schedule_taken_source (root : RootOutput) (token : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : StateH n source P KemSK)
    (prior : InvW setup.hmac before)
    (taken : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take token before.1.1.server).1 = some ready) :
    Prod.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root))) id <$>
      simulateQ (CellService.worldZero setup.source root)
        ((serverScheduleH setup.source (ready.reference, initial)).run before) =
      simulateQ (CellService.worldZero setup.source root)
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial
          (recordCallbacksH setup codec)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native
            (sourceRoots setup.source root before.1.1) ready.reference initial)).run before) :=
  server_schedule_source setup codec root (ready.reference, initial) before
    (taken_root_known setup.hmac token before prior ready taken).2

private theorem schedule_run (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK) :
    (serverScheduleH kdf request).run before =
      (fun born => ((match born with
        | none => .div
        | some value => initialPendingH request.2 value), after_schedule before)) <$>
      prepareBirthH kdf false (before.1.1.roots request.1) := by
  simp only [serverScheduleH, recordKindH, nativeWorkH, referenceHandleH,
    StateT.run, bind_apply, lift_apply, bind_map_left, pure_bind, Bool.false_eq_true, ite_false, ite_true]
  simp only [map_eq_bind_pure_comp]
  apply bind_congr
  intro born
  cases born <;> rfl

/-- Every actual internal Server schedule preserves references, the cache, live sessions and the permanent observation history. -/
theorem server_schedule_frame (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK)
    (result : RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)) × StateH n source P KemSK)
    (supported : result ∈ support ((serverScheduleH kdf request).run before)) :
    ReferenceFrame before result.2 := by
  rw [schedule_run, support_map] at supported
  obtain ⟨born, _first, rfl⟩ := supported
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Complete internal Server schedule preservation follows from the concrete reference frame without a source callback premise. -/
theorem server_schedule_inv (hmac : PqxdhSecretInputKdf.HmacSha512)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK)
    (result : RustM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)) × StateH n source P KemSK)
    (prior : InvW hmac before)
    (supported : result ∈ support ((serverScheduleH kdf request).run before)) : InvW hmac result.2 :=
  referenceFrame_inv hmac before result.2 prior (server_schedule_frame kdf request before result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.initial_records_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.initial_records_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_taken_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_taken_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_schedule_inv
