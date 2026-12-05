-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlSelectedAccept
/-! The actual selected-root first-record birth uses the existing directional cell request and returns its original material with opaque successor coordinates. All full-state schedule markers remain source effects rather than a supplied success certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

set_option backward.isDefEq.respectTransparency false in
/-- The selected-root birth keeps both opaque lineage coordinates and obtains its first material from the actual directional cell. -/
theorem prepare_birth_root_run (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (beacon : Bool) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (prepareBirthH crypto beacon .root) =
      pure (some (postBirthH beacon (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0),
        RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material
          (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt crypto
            (world.start .serverToBeacon) (world.cells .serverToBeacon) 0)))) := by
  simp only [prepareBirthH, initialChainsH, chainStep,
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step, bind_pure_comp,
    simulateQ_map, simulateQ_spec_query, lineageCells,
    QueryImpl.add_apply_inl, CellService.impl, map_pure]
  rfl

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let actual ← work before; next actual.1 actual.2) := rfl
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl
private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work : StateT S m A) before = (fun value => (value, before)) <$> work := by
  simpa only [StateT.run, bind_pure_comp] using StateT.run_lift work before

/-- The two original first-record markers append in order and charge exactly one native KDF while retaining every other coordinate. -/
noncomputable def buildScheduleAfter {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : StateH n source P KemSK) : StateH n source P KemSK :=
  let current := before.1.1
  let world := current.server.world.world
  let counters := { world.primitive.1 with native := Function.update world.primitive.1.native RawCtxMixedOwner.CallKind.kdf (world.primitive.1.native .kdf + 1) }
  let charged := { world with primitive := (counters, world.primitive.2) }
  let environment := { current.server.world with
    recordRequests := current.server.world.recordRequests ++ [.initialKdf] ++ [.ratchetKdf],
    world := charged }
  (({ current with server := { current.server with world := environment } }, before.1.2), before.2)

set_option backward.isDefEq.respectTransparency false in
/-- The actual selected-root Server schedule preserves its full ordered marker and counter poststate and uses the real first directional material. -/
theorem server_schedule_root_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK) (rooted : before.1.1.roots request.1 = .root) :
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((serverScheduleH crypto request).run before) =
      pure (initialPendingH request.2
        (postBirthH false (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0),
          RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material
            (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt crypto
              (world.start .serverToBeacon) (world.cells .serverToBeacon) 0))), buildScheduleAfter before) := by
  simp only [serverScheduleH, recordKindH, nativeWorkH, referenceHandleH,
    StateT.run, bind_apply, lift_apply,
    simulateQ_bind, bind_map_left, map_pure, pure_bind,
    Bool.false_eq_true, ite_false, ite_true, rooted]
  rw [prepare_birth_root_run]
  simp only [pure_bind, pure_apply, simulateQ_pure]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original fixed public template derives its own successful sequence-one, prefixed raw context while installing the supplied actual opaque kernel and material. -/
theorem initial_pending_fields (initial : RegistrationBoundKeySchedule.PublicInitial)
    (kernel : KernelH) (material : RatchetMaterial) :
    ∃ pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH,
      initialPendingH initial (.ok kernel, material) = .ok (.Ok pending) ∧
      pending.state = ⟨initial.candidate, initial.binding, initial.application⟩ ∧
      pending.kernel = kernel ∧ pending.material = material ∧
      pending.context.plaintext = initial.application ∧ pending.context.encoding = .Raw ∧
      pending.sequence.val = 1 ∧ ∃ header, pending.context.prefix = .Some header := by
  let zero : PqxdhSecretInputKdf.RootOutput := List.Vector.replicate 32 0
  let output : PqxdhFullSecretInputKdf.FullOutput := List.Vector.replicate 76 0
  obtain ⟨_initialKernel, bound, next, _kernelRun, _boundRun, _boundBytes, resumed,
      state, _entry, context, sequence, _requested, _input, _info⟩ :=
    BeaconcryptCore.Refinement.RegistrationRecords.server_kdf_prefix_refines
      (RegistrationBoundKeySchedule.restore initial) (RawCtxSelectedInitialConstructor.response64 (zero ++ zero))
  obtain ⟨finished, finishedRun, finishedState, finishedContext, finishedSequence, _control⟩ :=
    BeaconcryptCore.Refinement.RegistrationRecords.server_step_kdf_refines next
      (RawCtxKdfRequestTable.fullResponse output)
  let pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH :=
    { RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project (fun _ => kernel) finished with
      material := material }
  refine ⟨pending, ?_, finishedState.trans state, rfl, rfl, ?_, ?_, ?_, bound.bytes, ?_⟩
  · rw [initial_pending_responses initial _ zero zero output]
    simp only [RegistrationSeedErasure.selected, resumed, bind_tc_ok, finishedRun]
    rfl
  · change finished.pending.seal.context.plaintext = initial.application
    rw [finishedContext, context]
    rfl
  · change finished.pending.seal.context.encoding = .Raw
    rw [finishedContext, context]
    rfl
  · change finished.pending.seal.sequence.val = 1
    rw [finishedSequence]
    exact sequence
  · change finished.pending.seal.context.prefix = .Some bound.bytes
    rw [finishedContext, context]
    rfl

/-- The actual first Server birth publishes counter one and retains the next selected chain and untouched opposite chain. -/
theorem post_birth_server_fields (first second : ChainH) :
    ∃ kernel : KernelH, postBirthH false first second = .ok kernel ∧
      kernel.control.send_sequence = 1#u64 ∧ kernel.control.receive_sequence = 0#u64 ∧
      kernel.send_chain = first ∧ kernel.receive_chain = second := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- In either prescribed eager control world the actual first Server schedule succeeds with real cell-zero material, opaque chains and the complete original marker poststate. -/
theorem control_server_schedule_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (direction : Direction) (stop : Direction → Nat)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : StateH n source P KemSK) (rooted : before.1.1.roots request.1 = .root) :
    ∃ pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH,
      simulateQ (CellService.impl crypto (controlWorld direction) stop + CellService.coins)
        ((serverScheduleH crypto request).run before) =
        pure (.ok (.Ok pending), buildScheduleAfter before) ∧
      pending.state = ⟨request.2.candidate, request.2.binding, request.2.application⟩ ∧
      pending.kernel.control.send_sequence = 1#u64 ∧ pending.kernel.control.receive_sequence = 0#u64 ∧
      pending.kernel.send_chain = (.serverToBeacon, .lineage 1) ∧
      pending.kernel.receive_chain = (.beaconToServer, .lineage 0) ∧
      pending.material = RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1)) ∧
      pending.context.plaintext = request.2.application ∧ pending.context.encoding = .Raw ∧
      pending.sequence.val = 1 ∧ ∃ header, pending.context.prefix = .Some header := by
  obtain ⟨kernel, born, sendSequence, receiveSequence, sending, receiving⟩ :=
    post_birth_server_fields (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0)
  obtain ⟨pending, prepared, state, represented, material, plaintext, encoding, sequence, header, prefixed⟩ :=
    initial_pending_fields request.2 kernel
      (RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material (controlCell 1)))
  have first : RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt crypto
      ((controlWorld direction).start .serverToBeacon) ((controlWorld direction).cells .serverToBeacon) 0 =
      controlCell 1 := by
    cases direction <;> simp [controlWorld, RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt]
  refine ⟨pending, ?_, state, ?_, ?_, ?_, ?_, material, plaintext, encoding, sequence, header, prefixed⟩
  · rw [server_schedule_root_run crypto (controlWorld direction) stop request before rooted, first, born, prepared]
  · rw [represented]; exact sendSequence
  · rw [represented]; exact receiveSequence
  · rw [represented]; exact sending
  · rw [represented]; exact receiving

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_birth_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_birth_root_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.buildScheduleAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.buildScheduleAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_schedule_root_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_schedule_root_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_pending_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.initial_pending_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_birth_server_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.post_birth_server_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_schedule_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_server_schedule_run
