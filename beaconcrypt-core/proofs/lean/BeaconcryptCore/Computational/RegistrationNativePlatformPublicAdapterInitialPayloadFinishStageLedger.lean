-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The current source initial Finish reaches one commitment hash on its parsed valid branch. The exact World effect charge survives the selected raw compiler, including commitment/AEAD failures; separate native/uniform counters remain explicitly projected. No success-only resource accounting is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger
open CtxRomAuth
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure (charge)
variable {n : Nat} {A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

/-- The actual source hash callback updates precisely the shared cache and one original hash-effect charge, retaining every protocol field. -/
theorem hash_world (bytes : Pqxdh.Bytes) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
      (PqxdhRecordLiftWorld.effects (.inr (.hash bytes))).run before =
      (fun result => (result.1, (charge .hash (erase before), result.2))) <$>
        (ctxRandomOracle ((), bytes)).run before.primitive.2 := by
  have forgotten := congrArg (Functor.map (fun result =>
    (result.1, (charge .hash (erase before), result.2))))
    (PqxdhRecordLiftWorld.countCoin_forget ((ctxRandomOracle ((), bytes)).run before.primitive.2) before.primitive.1.uniform)
  simp only [PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled,
    StateT.run, bind_pure_comp, Functor.map_map, PqxdhRecordLiftWorld.chargeEffect,
    erase, charge, PqxdhRecordLiftInterface.effectKind] at forgotten ⊢
  exact forgotten

/-- Every pure continuation of the reached hash, including either native rejection, retains that exact charge. -/
theorem one_hash_world (bytes : Pqxdh.Bytes) (finish : CtxDigest → A) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
      (simulateQ PqxdhRecordLiftWorld.effects (do
        let digest ← PqxdhDeploymentEnvironment.request (.hash bytes)
        pure (finish digest) : OracleComp (EnvEffects n) A)).run before =
      (fun result => (finish result.1, (charge .hash (erase before), result.2))) <$>
        (ctxRandomOracle ((), bytes)).run before.primitive.2 := by
  have actual := congrArg (Functor.map (fun result => (finish result.1, result.2))) (hash_world bytes before)
  simp only [PqxdhDeploymentEnvironment.request, bind_pure_comp, simulateQ_map,
    simulateQ_spec_query, StateT.run_map, Functor.map_map] at actual ⊢
  convert actual using 1
  rfl

private theorem cache_one_hash
    (admin : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) (StateT CtxRO.QueryCache ProbComp))
    (bytes : Pqxdh.Bytes) (finish : CtxDigest → A) (before : CtxRO.QueryCache) :
    (simulateQ (PqxdhDeploymentEnvironment.ctxEffects admin) (do
      let digest ← PqxdhDeploymentEnvironment.request (.hash bytes)
      pure (finish digest) : OracleComp (EnvEffects n) A)).run before =
      (fun result => (finish result.1, result.2)) <$> (ctxRandomOracle ((), bytes)).run before := by
  simp only [PqxdhDeploymentEnvironment.request, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
    PqxdhDeploymentEnvironment.ctxEffects, StateT.run_map]

/-- Every actually emitted private target framing has one source hash charge, even when its raw reply is None. -/
theorem raw_encoded (target : CtxUnclaimedAcceptance.Target) (answer : Option Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx
      (.inl (.inr (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target))) answer before = charge .hash before := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode_encode, Option.isSome_some, ite_true]

noncomputable def ctxSource (real : Bool) (crypto : Pqxdh.Crypto) (key : CtxKey) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec
      (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × AdaptiveCtxDynamicKnownKeys.SourceState) ProbComp) :=
  fun query before => (fun result => (result.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx query result.1 before.1, result.2))) <$>
      (AdaptiveCtxDynamicKnownKeys.sourceImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key query).run before.2

/-- The current selected opening compiler charges exactly its reached raw hash in both real and random modes. Invalid frames retain their zero-call branch. -/
theorem client_world (real : Bool) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n)
    (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (ctxSource real crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run (before, component) =
      (fun result => (result.1,
        ((if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
          then charge .hash before else before), result.2))) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run component := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client, dite_eq_left valid, ite_eq_left valid]
    split
    · rename_i parsed
      simp only [RawCtxFrameDecoding.fromPayload,
        ite_eq_right (show ¬(RegistrationBeaconBoundSource.frame descriptor).payload.length ≤ 80 by have := valid.2.1; omega)] at parsed
      cases parsed
    · rename_i slices parsed
      simp only [simulateQ_map, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall, simulateQ_spec_query,
        map_apply, ctxSource, raw_encoded, Functor.map_map, StateT.run]
      rfl
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client, dite_eq_right valid,
      simulateQ_pure, StateT.run_pure, map_pure, ite_eq_right valid]

/-- The entire actual initial opening retains all protocol World fields, the same cache, and exactly its reached hash charge. Both rejection paths are included. -/
theorem opening_world
    (admin : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) (StateT CtxRO.QueryCache ProbComp))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (before : PqxdhRecordLiftWorld.State n)
    (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
      (simulateQ PqxdhRecordLiftWorld.effects
        (RegistrationBeaconRecordSourceProgram.fromOutput source writer descriptor
          (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run before =
      (fun result => (result.1,
        ((if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
          then charge .hash (erase before) else erase before), result.2.cache))) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run
            { component with cache := before.primitive.2 } := by
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · cases parsed : RawCtxFrameDecoding.fromPayload (RegistrationBeaconBoundSource.frame descriptor).payload with
    | none =>
      simp only [RawCtxFrameDecoding.fromPayload,
        ite_eq_right (show ¬(RegistrationBeaconBoundSource.frame descriptor).payload.length ≤ 80 by have := valid.2.1; omega)] at parsed
      cases parsed
    | some slices =>
      let output := PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed
      let input := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor output
      let finish := fun digest : CtxDigest =>
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor
          (PqxdhOrderedChainHybrids.nextChain output.1, output.2)
          (if digest.toList = slices.commitment then
            RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.normalize
              (RawCtxSourceOpen.baseOpen source.crypto (RawCtxSourceOpen.baseInput input slices)) else none)
      have worldActual := one_hash_world (RawCtxSourceOpen.hashInput input slices) finish before
      have cacheActual := cache_one_hash admin (RawCtxSourceOpen.hashInput input slices) finish before.primitive.2
      have selected := RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.opening_source admin source writer
        descriptor key nonce seed { component with cache := before.primitive.2 }
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_parsed source writer descriptor output slices valid parsed] at selected ⊢
      have joined := cacheActual.symm.trans selected
      have observed := congrArg (Functor.map (fun result => (result.1, (charge .hash (erase before), result.2)))) joined
      simp only [Functor.map_map] at observed
      simp only [ite_eq_left valid]
      exact worldActual.trans observed
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_rejected source writer descriptor _ valid]
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client, dite_eq_right valid,
      simulateQ_pure, StateT.run_pure, map_pure, ite_eq_right valid]

/-- Literal current source opening and the actual charged selected-CTX leaf have the same complete World/cache observation, with no success or input-equality premise. -/
theorem selected_source
    (admin : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) (StateT CtxRO.QueryCache ProbComp))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (before : PqxdhRecordLiftWorld.State n)
    (component : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, (erase result.2, result.2.primitive.2))) <$>
      (simulateQ PqxdhRecordLiftWorld.effects
        (RegistrationBeaconRecordSourceProgram.fromOutput source writer descriptor
          (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run before =
    (fun result => (result.1, (result.2.1, result.2.2.cache))) <$>
      (simulateQ (ctxSource true source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run
          (erase before, { component with cache := before.primitive.2 }) := by
  have mapped := congrArg (Functor.map (fun result => (result.1, (result.2.1, result.2.2.cache))))
    (client_world true source.crypto key descriptor nonce seed (erase before) { component with cache := before.primitive.2 })
  simp only [Functor.map_map] at mapped
  exact (opening_world admin source writer descriptor key nonce seed before component).trans mapped.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.hash_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.hash_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.one_hash_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.one_hash_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.opening_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.opening_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.raw_encoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.raw_encoded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.client_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.client_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageLedger.selected_source
