-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconBirth
/-! The actual current sequence-one source factor uses one opening input and the already consumed kernel. This removes the obsolete pre-consumption chain from the selected client while preserving actual optional plaintext and corrected final admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource
open BeaconcryptCore.Refinement
open CtxRomAuth
open RegistrationBeaconBoundSource (PublicAgreement frame context observe)
open PqxdhSecretInputKdf (RootOutput)

noncomputable def native (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    QueryImpl RawCtxSourceOpen.NativeSpec (OracleComp CtxRO)
  | .inl request => pure (RawCtxSourceHkdf.response source.crypto request)
  | .inr request => RawCtxSourceOpen.romAdapter source.crypto request

noncomputable def primitive (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    QueryImpl RawCtxWholeOwner.PrimitiveSpec (OracleComp CtxRO) := native source ∘ₛ RawCtxSourceOpen.nativeAdapter

private theorem primitive_open (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (input : RawCtxWholeOwner.OpenInput) :
    primitive source (.inr input) = simulateQ (RawCtxSourceOpen.romAdapter source.crypto) (RawCtxSourceOpen.openInput input) := by
  unfold primitive
  rw [QueryImpl.apply_compose]
  dsimp only [RawCtxSourceOpen.nativeAdapter]
  rw [←QueryImpl.simulateQ_compose]
  congr 1
  funext query
  cases query <;> rfl

private theorem arguments_getters (pending : ReceiveOpen RawCtxWholeOwner.OpenContext)
    (material : ratchet.RatchetMaterial) (sequence : U64)
    (selected : pending.material = .ok (.Some material)) (sequenced : pending.sequence = .ok sequence) :
    RawCtxWholeOwner.arguments pending = some ⟨material, sequence, pending.context⟩ := by
  have hm : pending.material_total.choose = .Some material :=
    RustM.ok.inj (pending.material_total.choose_spec.symm.trans selected)
  have hs : pending.sequence_total.choose = sequence :=
    RustM.ok.inj (pending.sequence_total.choose_spec.symm.trans sequenced)
  simp only [RawCtxWholeOwner.arguments, hm, hs]

private theorem prim_open (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (response : ratchet.RatchetKdfResponse)
    (opening : RawCtxInterpretedOpening.Opening RawCtxSelectedChain.Slot RawCtxSelectedChain.Slot ratchet.RatchetMaterial RawCtxWholeOwner.OpenContext)
    (material : ratchet.RatchetMaterial) (sequence : U64)
    (selected : RawCtxInterpretedOpening.material opening = .ok (.Some material))
    (sequenced : RawCtxInterpretedOpening.sequence opening = .ok sequence) :
    PqxdhServerAuthBeaconFactor.primLabels (primitive source) source response (.inr opening) =
      RawCtxSharedOpeningConsumer.apiReply sequence opening.context <$>
        simulateQ (RawCtxSourceOpen.romAdapter source.crypto)
          (RawCtxSourceOpen.openInput ⟨material, sequence, opening.context⟩) := by
  dsimp only [PqxdhServerAuthBeaconFactor.primLabels]
  rw [QueryImpl.apply_compose]
  rw [RawCtxWholeOwner.adapter_present _ ⟨material, sequence, opening.context⟩ (by
    apply arguments_getters
    · rw [RawCtxInterpretedOpening.native_material, RawCtxChainInterpretation.opening_material_chains]
      exact selected
    · rw [RawCtxInterpretedOpening.native_sequence, RawCtxChainInterpretation.opening_sequence_chains]
      exact sequenced)]
  simp only [bind_pure_comp, simulateQ_map, simulateQ_spec_query, primitive_open]
  apply map_congr
  intro reply
  cases reply <;> rfl

private theorem program_call (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (response : ratchet.RatchetKdfResponse)
    (opening : RawCtxInterpretedOpening.Opening RawCtxSelectedChain.Slot RawCtxSelectedChain.Slot ratchet.RatchetMaterial RawCtxWholeOwner.OpenContext) :
    simulateQ (primitive source) (PqxdhServerAuthBeaconFactor.primLabels
      (QueryImpl.ofLift RawCtxWholeOwner.PrimitiveSpec (OracleComp RawCtxWholeOwner.PrimitiveSpec)) source response (.inr opening)) =
      PqxdhServerAuthBeaconFactor.primLabels (primitive source) source response (.inr opening) := by
  simp only [PqxdhServerAuthBeaconFactor.primLabels, QueryImpl.apply_compose, simulateQ_ofLift_eq_self]

/-- The actual normalized current initial receive performs one real opening on its consumed material and retains the complete post-sequence-one kernel. -/
theorem program_one (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) :
    simulateQ (primitive source) (RegistrationBeaconSeed.program source descriptor output) =
      if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (absBytes descriptor.binding.associated_data) (frame descriptor) then
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor
          (PqxdhOrderedChainHybrids.nextChain output.1, output.2) <$>
            simulateQ (RawCtxSourceOpen.romAdapter source.crypto)
              (RawCtxSourceOpen.openInput ⟨RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material output.1),
                1#u64, context descriptor⟩)
      else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)) := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (frame descriptor)
  · simp only [RegistrationBeaconSeed.program, ite_eq_left valid, simulateQ_map]
    rw [program_call]
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish
    conv_rhs => rw [←Functor.map_map]
    apply congrArg (Functor.map (observe descriptor
      (PqxdhRecordLiftWorld.kernel .beacon (PqxdhOrderedChainHybrids.nextChain output.1, output.2))))
    apply prim_open <;> rfl
  · simp only [RegistrationBeaconSeed.program, ite_eq_right valid, simulateQ_pure]

noncomputable def input (descriptor : PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) : RawCtxWholeOwner.OpenInput :=
  ⟨RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material output.1), 1#u64, context descriptor⟩

/-- The one fixed key-free decoder and selected-key client implement the complete actual sequence-one source factor, with unchanged result and shared cache for every payload and optional opening reply. -/
theorem client_program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto
        (RawCtxSourceOpen.sourceKey (input descriptor output)))
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor
          (RawCtxSourceOpen.sourceNonce (input descriptor output)) (PqxdhOrderedChainHybrids.nextChain output.1, output.2))).run before =
      (simulateQ ctxRandomOracle (simulateQ (primitive source) (RegistrationBeaconSeed.program source descriptor output))).run before.cache := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_run, program_one]
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (frame descriptor)
  · rw [dite_eq_left valid, ite_eq_left valid]
    split
    · rename_i rejected
      simp only [RawCtxFrameDecoding.fromPayload,
        ite_eq_right (show ¬(frame descriptor).payload.length ≤ 80 by have := valid.2.1; omega)] at rejected
      cases rejected
    · rename_i slices parsed
      have typed := RawCtxSourceOpen.openInput_typed source.crypto (input descriptor output) slices parsed valid.2.2
      change simulateQ (RawCtxSourceOpen.romAdapter source.crypto)
        (RawCtxSourceOpen.openInput ⟨RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material output.1),
          1#u64, context descriptor⟩) = _ at typed
      rw [typed, simulateQ_map, StateT.run_map, Functor.map_map]
      rfl
  · simp only [dite_eq_right valid, ite_eq_right valid, simulateQ_pure, StateT.run_pure, map_pure]

private theorem joined_input (descriptor : PublicAgreement) (key : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) :
    input descriptor (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed) =
      RawCtxSelectedMessageOpening.nativeInput key nonce 1#u64 (context descriptor) := by
  have material := congrArg Prod.fst (PqxdhDeploymentHiddenLayout.split_join (key, nonce) seed)
  change PqxdhOrderedChainHybrids.material (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed).1 = (key, nonce) at material
  simp only [input, RawCtxSelectedMessageOpening.nativeInput, RawCtxSelectedMessageKey.interpret, material]

/-- Splitting the actual 108-byte cell removes the selected key entirely from executable Finish code: it receives only nonce12, the post-consumption seed64 and public source fields. Byte aliases remain allowed. -/
theorem joined_client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (key : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) (seed : PqxdhRecordLiftSeed.Seed)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run before =
      (simulateQ ctxRandomOracle (simulateQ (primitive source)
        (RegistrationBeaconSeed.program source descriptor (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)))).run before.cache := by
  have same := client_program source descriptor (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed) before
  rw [joined_input, RawCtxSelectedMessageOpening.selected_key, RawCtxSelectedMessageOpening.selected_nonce,
    PqxdhDeploymentHiddenLayout.joinOutput_next] at same
  simpa only [PqxdhDeploymentHiddenLayout.joinOutput, Prod.mk.eta] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.program_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.program_one

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.client_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.client_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.joined_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.joined_client
