-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource
/-! The current source Finish and the ordinary CTX opening retain the same complete shared cache. Native optional plaintext representation is normalized at its real boundary; the final admission repeats that conversion, so unrepresentable plaintext rejects on both paths without an additional AEAD-length assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive
open CtxRomAuth
open RegistrationBeaconBoundSource (PublicAgreement frame context observe)
variable {Auxiliary A : Type}

def normalize (reply : Option Pqxdh.Bytes) : Option Pqxdh.Bytes :=
  (RegistrationRawSealBridge.toOption (RegistrationAuthenticationShared.openedBytes reply)).map TranscriptAuthParts.absSlice

/-- Final current registration admission repeats the same native representation check; no malformed oversized plaintext becomes a success. -/
theorem admission (descriptor : PublicAgreement) (kernel : ConcreteRatchetKernel)
    (sequence : U64) (selected : RawCtxWholeOwner.OpenContext) (reply : Option Pqxdh.Bytes) :
    observe descriptor kernel (RawCtxSharedOpeningConsumer.apiReply sequence selected (normalize reply)) =
      observe descriptor kernel (RawCtxSharedOpeningConsumer.apiReply sequence selected reply) := by
  cases reply with
  | none => rfl
  | some bytes =>
    cases converted : RegistrationAuthenticationShared.openedBytes (some bytes) with
    | none => simp only [normalize, converted, RegistrationRawSealBridge.toOption, Option.map_none,
        observe, RawCtxSharedOpeningConsumer.apiReply, RegistrationRawReceiveBridge.finishAdmission]
    | some plaintext =>
      simp only [normalize, converted, RegistrationRawSealBridge.toOption, Option.map_some,
        observe, RawCtxSharedOpeningConsumer.apiReply, RegistrationRawReceiveBridge.finishAdmission,
        RegistrationRawSealBridge.opened_roundtrip]

noncomputable def opening (crypto : Pqxdh.Crypto) :
    QueryImpl RawCtxSourceOpen.OpenSpec (StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp)
  | .inl bytes => RawCtxSharedPrimitive.openingImpl crypto (.inl bytes)
  | .inr input => pure (normalize (RawCtxSourceOpen.baseOpen crypto input))

noncomputable def actualOpening (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) :
    QueryImpl RawCtxSourceOpen.OpenSpec (StateT (RawCtxSharedPrimitive.SharedState Auxiliary) ProbComp) :=
  RegistrationRawReceiveBridge.implementation source writer ∘ₛ
    (RegistrationRawReceiveBridge.modelAdapter ∘ₛ RawCtxSourceOpen.openLift)

private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S A B : Type}
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before

private theorem actual_query (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (query : RawCtxSourceOpen.OpenSpec.Domain) :
    actualOpening (Auxiliary := Auxiliary) source writer query = opening source.crypto query := by
  cases query with
  | inl bytes =>
    funext state
    simp only [actualOpening, QueryImpl.apply_compose, RawCtxSourceOpen.openLift,
      RegistrationRawReceiveBridge.modelAdapter, simulateQ_spec_query,
      bind_pure_comp, RegistrationRawReceiveBridge.implementation,
      RegistrationRawReceiveBridge.primitiveImplementation, MldsaSharedNative.authLift,
      simulateQ_map, MldsaSharedSource.implementation, MldsaSharedNative.primitives,
      MldsaSharedNative.authentication, StateT.run, map_apply, Functor.map_map,
      RegistrationRawSealBridge.toOption, Option.map_some, RegistrationAuthenticationShared.digest_array_bytes,
      opening, RawCtxSharedPrimitive.openingImpl]
  | inr input => rfl

private theorem input_normalized (crypto : Pqxdh.Crypto) (input : RawCtxWholeOwner.OpenInput) :
    simulateQ (opening (Auxiliary := Auxiliary) crypto) (RawCtxSourceOpen.openInput input) =
      normalize <$> simulateQ (RawCtxSharedPrimitive.openingImpl crypto) (RawCtxSourceOpen.openInput input) := by
  unfold RawCtxSourceOpen.openInput
  split
  · simp only [simulateQ_pure, map_pure]
    rfl
  · split
    · unfold RawCtxSourceOpen.openSlices
      simp only [simulateQ_bind, simulateQ_spec_query, opening, map_bind]
      apply bind_congr
      intro digest
      cases digest with
      | none => simp only [simulateQ_pure, map_pure]; rfl
      | some value =>
        dsimp only
        split <;> rfl
    · simp only [simulateQ_pure, map_pure]
      rfl

private theorem source_open (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (input : RawCtxWholeOwner.OpenInput) :
    RegistrationBeaconBoundSource.primitive (Auxiliary := Auxiliary) source writer (.inr input) =
      simulateQ (actualOpening source writer) (RawCtxSourceOpen.openInput input) := by
  unfold RegistrationBeaconBoundSource.primitive actualOpening
  simp only [QueryImpl.apply_compose, RawCtxSourceOpen.nativeAdapter, ←QueryImpl.simulateQ_compose]

/-- The actual source opening has precisely the real CTX cache effects and the real native optional representation; no writer or extra random draw is introduced. -/
theorem opening_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (input : RawCtxWholeOwner.OpenInput)
    (ambient : Auxiliary) (cache : CtxRO.QueryCache) :
    (RegistrationBeaconBoundSource.primitive source writer (.inr input)).run (ambient, cache) =
      (fun result => (normalize result.1, (ambient, result.2))) <$>
        (simulateQ ctxRandomOracle (simulateQ (RawCtxSourceOpen.romAdapter source.crypto)
          (RawCtxSourceOpen.openInput input))).run cache := by
  have handlers : actualOpening (Auxiliary := Auxiliary) source writer = opening source.crypto :=
    funext (actual_query source writer)
  rw [source_open, handlers, input_normalized, StateT.run_map, RawCtxSharedPrimitive.opening_complete, Functor.map_map]

private theorem arguments_getters (pending : ReceiveOpen RawCtxWholeOwner.OpenContext)
    (material : ratchet.RatchetMaterial) (sequence : U64)
    (selected : pending.material = .ok (.Some material)) (sequenced : pending.sequence = .ok sequence) :
    RawCtxWholeOwner.arguments pending = some ⟨material, sequence, pending.context⟩ := by
  have hm : pending.material_total.choose = .Some material :=
    RustM.ok.inj (pending.material_total.choose_spec.symm.trans selected)
  have hs : pending.sequence_total.choose = sequence :=
    RustM.ok.inj (pending.sequence_total.choose_spec.symm.trans sequenced)
  simp only [RawCtxWholeOwner.arguments, hm, hs]

private theorem prim_open {m : Type → Type} [Monad m] [LawfulMonad m]
    (prim : QueryImpl RawCtxWholeOwner.PrimitiveSpec m) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (response : ratchet.RatchetKdfResponse)
    (opening : RawCtxInterpretedOpening.Opening RawCtxSelectedChain.Slot RawCtxSelectedChain.Slot ratchet.RatchetMaterial RawCtxWholeOwner.OpenContext)
    (material : ratchet.RatchetMaterial) (sequence : U64)
    (selected : RawCtxInterpretedOpening.material opening = .ok (.Some material))
    (sequenced : RawCtxInterpretedOpening.sequence opening = .ok sequence) :
    PqxdhServerAuthBeaconFactor.primLabels prim source response (.inr opening) =
      RawCtxSharedOpeningConsumer.apiReply sequence opening.context <$>
        prim (.inr ⟨material, sequence, opening.context⟩) := by
  dsimp only [PqxdhServerAuthBeaconFactor.primLabels]
  rw [QueryImpl.apply_compose]
  rw [RawCtxWholeOwner.adapter_present _ ⟨material, sequence, opening.context⟩ (by
    apply arguments_getters
    · rw [RawCtxInterpretedOpening.native_material, RawCtxChainInterpretation.opening_material_chains]
      exact selected
    · rw [RawCtxInterpretedOpening.native_sequence, RawCtxChainInterpretation.opening_sequence_chains]
      exact sequenced)]
  simp only [bind_pure_comp, simulateQ_map, simulateQ_spec_query]
  apply map_congr
  intro reply
  cases reply <;> rfl

private theorem program_call {m : Type → Type} [Monad m] [LawfulMonad m]
    (prim : QueryImpl RawCtxWholeOwner.PrimitiveSpec m) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (response : ratchet.RatchetKdfResponse)
    (opening : RawCtxInterpretedOpening.Opening RawCtxSelectedChain.Slot RawCtxSelectedChain.Slot ratchet.RatchetMaterial RawCtxWholeOwner.OpenContext) :
    simulateQ prim (PqxdhServerAuthBeaconFactor.primLabels
      (QueryImpl.ofLift RawCtxWholeOwner.PrimitiveSpec (OracleComp RawCtxWholeOwner.PrimitiveSpec)) source response (.inr opening)) =
      PqxdhServerAuthBeaconFactor.primLabels prim source response (.inr opening) := by
  simp only [PqxdhServerAuthBeaconFactor.primLabels, QueryImpl.apply_compose, simulateQ_ofLift_eq_self]

/-- The actual normalized current initial receive performs one real opening on its consumed material and retains the complete post-sequence-one kernel. -/
private theorem program_once {m : Type → Type} [Monad m] [LawfulMonad m]
    (prim : QueryImpl RawCtxWholeOwner.PrimitiveSpec m) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) :
    simulateQ prim (RegistrationBeaconSeed.program source descriptor output) =
      if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (absBytes descriptor.binding.associated_data) (frame descriptor) then
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor
          (PqxdhOrderedChainHybrids.nextChain output.1, output.2) <$>
            prim (.inr ⟨RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material output.1),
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

/-- The literal normalized source program exposes its one-opening form in any lawful target monad, retaining the actual valid-frame refusal branch. -/
theorem program_one {m : Type → Type} [Monad m] [LawfulMonad m]
    (prim : QueryImpl RawCtxWholeOwner.PrimitiveSpec m) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) :
    simulateQ prim (RegistrationBeaconSeed.program source descriptor output) =
      if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (absBytes descriptor.binding.associated_data) (frame descriptor) then
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor
          (PqxdhOrderedChainHybrids.nextChain output.1, output.2) <$>
            prim (.inr ⟨RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material output.1),
                1#u64, context descriptor⟩)
      else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)) :=
  program_once prim source descriptor output

/-- The entire actual current Beacon Finish source factor equals the one-opening CTX program, with its real optional admission and complete shared poststate, without a caller execution equality or a plaintext-size premise. -/
theorem program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (output : PqxdhServerAuthKeySchedule.Output) (writer : RawCtxMixedShared.Writer)
    (ambient : Auxiliary) (cache : CtxRO.QueryCache) :
    (simulateQ (RegistrationBeaconBoundSource.primitive source writer)
      (RegistrationBeaconSeed.program source descriptor output)).run (ambient, cache) =
      (fun result => (result.1, (ambient, result.2))) <$>
        (simulateQ ctxRandomOracle (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.primitive source)
          (RegistrationBeaconSeed.program source descriptor output))).run cache := by
  rw [program_once, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.program_one]
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (absBytes descriptor.binding.associated_data) (frame descriptor)
  · simp only [ite_eq_left valid, StateT.run_map, simulateQ_map]
    rw [opening_source]
    simp only [Functor.map_map]
    apply map_congr
    intro result
    exact Prod.ext (admission descriptor
      (PqxdhRecordLiftWorld.kernel .beacon (PqxdhOrderedChainHybrids.nextChain output.1, output.2))
      1#u64 (context descriptor) result.1) rfl
  · simp only [ite_eq_right valid, StateT.run_pure, simulateQ_pure, map_pure]

/-- The actual current source Beacon record executor reaches that same CTX program at its actual source key-schedule output. -/
theorem source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (erased : Std.Array U8 227#usize) (descriptor : PublicAgreement) (root : PqxdhSecretInputKdf.RootOutput)
    (ambient : Auxiliary) (cache : CtxRO.QueryCache) :
    (RegistrationBeaconRecordExecutor.execute source writer (RegistrationBeaconBoundSource.atRoot descriptor root)).run (ambient, cache) =
      (fun result => (result.1, (ambient, result.2))) <$>
        (simulateQ ctxRandomOracle (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.primitive source)
          (RegistrationBeaconSeed.program source descriptor (PqxdhServerAuthKeySchedule.fromRoot source root)))).run cache := by
  rw [RegistrationBeaconBoundSource.source_factor source writer erased descriptor root, RegistrationBeaconSeed.program_source]
  exact program source descriptor _ writer ambient cache

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.admission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.program_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.program_one
