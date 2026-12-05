-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsPayloadSource
/-! The public first-record template is independent of both supplied KDF replies once its actual opaque kernel and material are installed. Generated source resumes retain the exact public state, context, logical key and sequence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
open BeaconcryptCore.Refinement PqxdhRefinement
open BeaconcryptCore.Refinement.RegistrationRecords
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfDomain)
open PqxdhFullSecretInputKdf (FullOutput)

private theorem rust_pure {Value : Type} (value : Value) : (pure value : RustM Value) = .ok value := rfl

private theorem pending_native (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : RootOutput) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (left right : RootOutput) (output : FullOutput) (first second : ChainH)
    (next : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle first) =
      RawCtxFreshChainCut.concreteChain (PqxdhOrderedChainHybrids.nextChain output))
    (other : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle second) =
      RawCtxFreshChainCut.concreteChain right) :
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel crypto root))
      (initialPendingH initial
        (postBirthH false first second, RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material output))) =
      RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
        (RawCtxSelectedInitialConstructor.response64 (left ++ right)) (RawCtxKdfRequestTable.fullResponse output) := by
  rw [initial_pending_responses initial _ left right output]
  obtain ⟨bound, boundRun, _boundBytes⟩ := registration_key_id_binding_abs initial.candidate.key_id
  have contextRun : record_effects.SealFrameContext.registration initial.application
      initial.candidate.key_id initial.candidate.server_identity_key_id initial.binding.associated_data =
      .ok (serverRecordContext (RegistrationBoundKeySchedule.restore initial) bound) := by
    simp [record_effects.SealFrameContext.registration, boundRun,
      pqxdh.RegistrationKeyIdBinding.as_bytes, serverRecordContext, RegistrationBoundKeySchedule.restore]
  have kernelRun (left right : RootOutput) :
      pqxdh.concrete.resume_initial_ratchet_kdf
        (PqxdhInitialRatchetComplementarity.serverPending
          (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero))
        (RawCtxSelectedInitialConstructor.response64 (left ++ right)) =
        ConcreteRatchetKernel.from_counters 0#u64 0#u64
          (RawCtxFreshChainCut.concreteChain left) (RawCtxFreshChainCut.concreteChain right) :=
    RegistrationSeedErasure.initial_kernel (RegistrationBoundKeySchedule.restore initial)
      (PqxdhRootTableInitialization.rootArray RegistrationBoundKeySchedule.zero) rfl left right
  simp only [RegistrationSeedErasure.selected, registration.ServerInitialKdf.resume,
    pqxdh.server_abort_candidate,
    kernelRun,
    RegistrationBoundKeySchedule.restore, pqxdh.ServerRegistrationCandidate.impl.key_id,
    pqxdh.ServerRegistrationCandidate.impl.server_identity_key_id,
    session.CompletedRegistrationBinding.impl.associated_data, contextRun, bind_tc_ok]
  obtain ⟨empty, emptyRun⟩ : ∃ result, core.slice.Slice.is_empty initial.application = .ok result := ⟨_, rfl⟩
  simp only [ConcreteRatchetKernel.from_counters, RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
    empty_material_slots, bind_tc_ok, record_effects.begin_record_send, serverRecordContext, emptyRun]
  cases empty
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, core.option.Option.is_none,
    core.option.Option.is_some, bind_tc_ok, begin_send, ratchet.control.advance_send]
  all_goals simp only [ite_eq_right (by decide : 0#u64 ≠ core.num.U64.MAX),
    show (0#u64 + 1#u64 : RustM _) = .ok 1#u64 from rfl,
    bind_tc_ok, ratchet.control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
    beq_self_eq_true, ratchet.control.RatchetState.impl.send_sequence, ite_true,
    RatchetChain.as_bytes, SymmetricRatchetKdfRequest.new,
    registration.ServerInitialSeal.resume, record_effects.RecordSendKdf.resume, SendKdf.resume,
    PqxdhRecordLiftSeed.response_step]
  all_goals simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_tc_ok,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.project]

  all_goals simp only [postBirthH, Bool.false_eq_true, ite_false, RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
    empty_material_slots, bind_tc_ok,
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust, rust_pure,
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
    RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native,
    renderKernel, RawCtxChainInterpretation.mapChains, next, other]


/-- The actual Server birth and fixed public template restore the two original supplied KDF resumes with no supplied payload equality. -/
theorem birth_pending_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : RootOutput) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (handle : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle)
    (kind : rootReferenceKind handle) :
    (fun born => match born with
      | none => (RustM.div : RustM (core.result.Result registration.ServerRecordAead pqxdh.ServerState))
      | some value => RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
          (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel crypto root))
          (initialPendingH initial value)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
        (prepareBirthH crypto false handle) =
      let halves := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.halves
        (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) handle)))
      let output := PqxdhJointKdf.productionStream crypto.crypto
        (FixedHkdfDomain.ratchet.address (halves .serverToBeacon).toList)
      pure (RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
        (RawCtxSelectedInitialConstructor.response64 (halves .serverToBeacon ++ halves .beaconToServer))
        (RawCtxKdfRequestTable.fullResponse output)) := by
  let halves := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.halves
    (PqxdhServerAuthKeySchedule.initializer crypto (RawCtxSelectedQueryTrace.rootVector
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
        (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) handle)))
  let output := PqxdhJointKdf.productionStream crypto.crypto
    (FixedHkdfDomain.ratchet.address (halves .serverToBeacon).toList)
  have chains := initial_chains_source crypto root handle kind
  cases found : initialChainsH crypto handle with
  | none => simp only [found, Option.map_none] at chains; cases chains
  | some pair =>
      rcases pair with ⟨first, second⟩
      rw [found] at chains
      have parts := Option.some.inj chains
      have first_chain : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle first) =
          RawCtxFreshChainCut.concreteChain (halves .serverToBeacon) := congrArg Prod.fst parts
      have second_chain : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle second) =
          RawCtxFreshChainCut.concreteChain (halves .beaconToServer) := congrArg Prod.snd parts
      have address : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest
          (RawCtxFreshChainCut.concreteChain (halves .serverToBeacon))) =
          FixedHkdfDomain.ratchet.address (halves .serverToBeacon).toList :=
        PqxdhLaterParentAlias.target_address _
      have response : RawCtxSourceHkdf.response crypto.crypto (RawCtxChainSend.nativeRequest
          (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle first))) =
          RawCtxKdfRequestTable.fullResponse output := by
        rw [first_chain, ← RawCtxKdfRequestTable.fullResponse_source, address]
      have checked := chain_step_source crypto root first
      rw [response, RawCtxFreshChainCut.decoded_parts] at checked
      simp only [prepareBirthH, found, bind_pure_comp, simulateQ_map, Functor.map_map]
      have constant := congrArg (fun work => (fun _ =>
        RegistrationSeedErasure.selected (RegistrationBoundKeySchedule.restore initial)
          (RawCtxSelectedInitialConstructor.response64 (halves .serverToBeacon ++ halves .beaconToServer))
          (RawCtxKdfRequestTable.fullResponse output)) <$> work) checked
      simp only [Functor.map_map, map_pure] at constant
      rw [← constant]
      apply PqxdhDeploymentEnvironmentReal.map_congr_support
      intro actual supported
      have projected : Prod.map (fun next =>
          RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
            (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle next)) id actual ∈
          support (Prod.map (fun next =>
            RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
              (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto root) (chainHandle next)) id <$>
            simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root) (chainStep first)) := by
        rw [support_map]
        exact ⟨actual, supported, rfl⟩
      rw [checked, mem_support_pure_iff] at projected
      have payload := Prod.mk.inj (by simpa only [Prod.map_def, id_eq] using projected)
      rw [payload.2]
      exact pending_native crypto root initial (halves .serverToBeacon) (halves .beaconToServer) output actual.1 second
        payload.1 (congrArg Prod.snd parts)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.birth_pending_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.birth_pending_source
