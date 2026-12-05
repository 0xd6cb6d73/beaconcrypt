-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled
import BeaconcryptCore.Computational.RegistrationBeaconReferenceNativeRecord
/-! The selected Finish source seam uses the existing private record-request ledger erasure. Actual current primitive effects and optional results remain exact; no reply reveals whether None came from commitment or AEAD rejection. The ordinary CTX client is joined to the literal material frontend's source opening at its shared-cache boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationBeaconReferenceNativeRecord (erase)
open PqxdhRecordLiftInterface (EnvEffects CapabilitySpec)
open CtxRomAuth
variable {n : Nat} {Auxiliary A : Type}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The actual current primitive read differs only in its preexisting private analysis marker. All real effects and source replies remain literal. -/
theorem read_erased (environment : QueryImpl (EnvEffects n) m)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawReceiveBridge.Spec.Domain) (before : EnvState Auxiliary) :
    Prod.map id erase <$> (RegistrationBeaconMaterialRead.read environment source writer query).run before =
      (fun reply => (reply, erase before)) <$>
        simulateQ environment (RegistrationBeaconRecordSourceProgram.read source writer query) := by
  simp only [RegistrationBeaconMaterialRead.read, RegistrationBeaconMaterialRead.charge,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp,
    Functor.map_map, Prod.map_def, id_eq, erase]

private noncomputable def unlogged (environment : QueryImpl (EnvEffects n) m)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer) :
    QueryImpl RegistrationRawReceiveBridge.Spec (StateT (EnvState Auxiliary) m) :=
  (environment ∘ₛ RegistrationBeaconRecordSourceProgram.read source writer).liftTarget _

private theorem lift_apply {S X : Type} (work : m X) (before : S) :
    (liftM work : StateT S m X) before = (fun reply => (reply, before)) <$> work := bind_pure_comp _ _

private theorem query_project (environment : QueryImpl (EnvEffects n) m)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawReceiveBridge.Spec.Domain) (before : EnvState Auxiliary) :
    Prod.map id erase <$> (RegistrationBeaconMaterialRead.read environment source writer query).run before =
      (unlogged environment source writer query).run (erase before) := by
  rw [read_erased]
  simp only [unlogged, QueryImpl.liftTarget_apply, StateT.run, lift_apply, QueryImpl.apply_compose]

/-- The complete source primitive program retains every environment field except the explicitly erased fine record-request list. -/
theorem read_program_erased (environment : QueryImpl (EnvEffects n) m)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (work : OracleComp RegistrationRawReceiveBridge.Spec A) (before : EnvState Auxiliary) :
    Prod.map id erase <$> (simulateQ (RegistrationBeaconMaterialRead.read environment source writer) work).run before =
      (fun reply => (reply, erase before)) <$>
        simulateQ environment (simulateQ (RegistrationBeaconRecordSourceProgram.read source writer) work) := by
  have transported := map_run_simulateQ_eq_of_query_map_eq _ _ erase
    (query_project environment source writer) work before
  simpa only [unlogged, simulateQ_liftTarget, StateT.run, lift_apply,
    QueryImpl.simulateQ_compose] using transported

/-- Source-labelled sequence-one opening has exactly the same operational effects after the existing marker erasure. -/
theorem primitive_program_erased (environment : QueryImpl (EnvEffects n) m)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (work : OracleComp RawCtxWholeOwner.PrimitiveSpec A) (before : EnvState Auxiliary) :
    Prod.map id erase <$>
      (simulateQ (RegistrationBeaconChargedSource.primitive (RegistrationBeaconMaterialRead.read environment source writer)) work).run before =
      (fun reply => (reply, erase before)) <$>
        simulateQ environment (simulateQ (RegistrationBeaconRecordSourceProgram.primitive source writer) work) := by
  simp only [RegistrationBeaconChargedSource.primitive, RegistrationBeaconRecordSourceProgram.primitive,
    QueryImpl.simulateQ_compose]
  exact read_program_erased environment source writer _ before

noncomputable def opening (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    QueryImpl RawCtxSourceOpen.OpenSpec (OracleComp (EnvEffects n))
  | .inl bytes => (fun digest : CtxDigest => some digest.toList) <$>
      PqxdhDeploymentEnvironment.request (.hash bytes)
  | .inr input => pure (RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.normalize
      (RawCtxSourceOpen.baseOpen source.crypto input))

private noncomputable def actualOpening (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer) :
    QueryImpl RawCtxSourceOpen.OpenSpec (OracleComp (EnvEffects n)) :=
  RegistrationBeaconRecordSourceProgram.read source writer ∘ₛ
    (RegistrationRawReceiveBridge.modelAdapter ∘ₛ RawCtxSourceOpen.openLift)

private theorem opening_query (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RawCtxSourceOpen.OpenSpec.Domain) : actualOpening (n := n) source writer query = opening source query := by
  cases query with
  | inl bytes =>
    simp only [actualOpening, QueryImpl.apply_compose, RawCtxSourceOpen.openLift,
      RegistrationRawReceiveBridge.modelAdapter, simulateQ_spec_query]
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      RegistrationBeaconRecordSourceProgram.read, QueryImpl.apply_compose,
      RegistrationNativePairedBeaconService.read]
    simp only [RegistrationBoundSourceCompiler.rawCompiler, QueryImpl.apply_compose,
      RegistrationBoundSourceCompiler.rawCallbacks, MldsaSharedNative.authLift, opening, bind_pure_comp]
    simp only [simulateQ_map, simulateQ_spec_query, RegistrationBoundSourceCompiler.sharedCompiler,
      Functor.map_map, RegistrationRawSealBridge.toOption, Option.map_some,
      RegistrationAuthenticationShared.digest_array_bytes]
  | inr input => rfl

/-- Literal source opening factors at its public-effect hash and native optional conversion, without exposing either failure branch. -/
theorem primitive_open (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxWholeOwner.OpenInput) :
    RegistrationBeaconRecordSourceProgram.primitive (n := n) source writer (.inr input) =
      simulateQ (opening source) (RawCtxSourceOpen.openInput input) := by
  trans simulateQ (actualOpening source writer) (RawCtxSourceOpen.openInput input)
  · unfold RegistrationBeaconRecordSourceProgram.primitive actualOpening
    simp only [QueryImpl.apply_compose, RawCtxSourceOpen.nativeAdapter, ←QueryImpl.simulateQ_compose]
  · have same : actualOpening (n := n) source writer = opening source := funext (opening_query source writer)
    rw [same]

/-- A valid parsed source opening emits exactly one real commitment hash even when commitment or AEAD later rejects. -/
theorem open_parsed (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxWholeOwner.OpenInput) (slices : RawCtxFrameDecoding.Slices)
    (parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload = some slices)
    (ad : input.context.associatedData.length = 151) :
    RegistrationBeaconRecordSourceProgram.primitive (n := n) source writer (.inr input) = (do
      let digest ← PqxdhDeploymentEnvironment.request (.hash (RawCtxSourceOpen.hashInput input slices))
      pure (if digest.toList = slices.commitment then
        RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.normalize
          (RawCtxSourceOpen.baseOpen source.crypto (RawCtxSourceOpen.baseInput input slices)) else none)) := by
  rw [primitive_open]
  simp only [RawCtxSourceOpen.openInput, parsed, ad, ite_true, RawCtxSourceOpen.openSlices,
    simulateQ_bind, simulateQ_spec_query, opening]
  rw [bind_map_left]
  apply bind_congr
  intro digest
  dsimp only
  split_ifs <;> simp only [simulateQ_spec_query, simulateQ_pure, opening]

/-- The source environment opening is its actual one-opening program before hash effects are interpreted. -/
theorem source_program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    RegistrationBeaconRecordSourceProgram.fromOutput (n := n) source writer descriptor output =
      simulateQ (RegistrationBeaconRecordSourceProgram.primitive source writer)
        (RegistrationBeaconSeed.program source descriptor output) := by
  rw [RegistrationBeaconRecordSourceProgram.output_program]
  simp only [RegistrationNativePairedBeaconService.program, RegistrationNativePairedBeaconService.opening,
    RegistrationBeaconRecordSourceProgram.primitive, RegistrationBeaconRecordSourceProgram.read,
    QueryImpl.simulateQ_compose]

/-- Invalid source frames reach no opening; valid sequence-one frames use exactly the actual consumed opening input. -/
theorem program_one (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    RegistrationBeaconRecordSourceProgram.fromOutput (n := n) source writer descriptor output =
      if RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
          (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor) then
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor
          (PqxdhOrderedChainHybrids.nextChain output.1, output.2) <$>
            RegistrationBeaconRecordSourceProgram.primitive source writer
              (.inr (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor output))
      else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)) := by
  rw [source_program, RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.program_one]
  rfl

/-- An invalid current source frame has no opening or hash effect. -/
theorem program_rejected (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output)
    (invalid : ¬RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)) :
    RegistrationBeaconRecordSourceProgram.fromOutput (n := n) source writer descriptor output =
      pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩)) := by
  rw [program_one, ite_eq_right invalid]

/-- The literal successful parsing boundary emits one commitment hash before either source rejection result. -/
theorem program_parsed (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output)
    (slices : RawCtxFrameDecoding.Slices)
    (valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor))
    (parsed : RawCtxFrameDecoding.fromPayload (RegistrationBeaconBoundSource.frame descriptor).payload = some slices) :
    RegistrationBeaconRecordSourceProgram.fromOutput (n := n) source writer descriptor output = (do
      let digest ← PqxdhDeploymentEnvironment.request (.hash
        (RawCtxSourceOpen.hashInput (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor output) slices))
      pure (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor
        (PqxdhOrderedChainHybrids.nextChain output.1, output.2)
        (if digest.toList = slices.commitment then
          RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.normalize
            (RawCtxSourceOpen.baseOpen source.crypto (RawCtxSourceOpen.baseInput
              (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor output) slices)) else none))) := by
  rw [program_one, ite_eq_left valid, open_parsed source writer _ slices parsed valid.2.2]
  simp only [map_bind, map_pure]

/-- The source environment's literal supplied-material opening is the selected key-free CTX client on the same cache. -/
theorem opening_source
    (admin : QueryImpl (CapabilitySpec n) (StateT CtxRO.QueryCache ProbComp))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (key : PqxdhSecretInputKdf.RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (PqxdhDeploymentEnvironment.ctxEffects admin)
      (RegistrationBeaconRecordSourceProgram.fromOutput source writer descriptor
        (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run before.cache =
      (fun result => (result.1, result.2.cache)) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run before := by
  have sourceRun := RegistrationBoundSourceCompiler.raw_factor admin source writer
    (RegistrationNativePairedBeaconService.program source descriptor (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)) () before.cache
  rw [RegistrationNativePairedBeaconService.program_source] at sourceRun
  rw [←RegistrationBeaconRecordSourceProgram.output_program] at sourceRun
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.joined source writer descriptor key nonce seed () before
  have equality := sourceRun.symm.trans actual
  have observed := congrArg (Functor.map (fun result => (result.1, result.2.2))) equality
  simpa only [Functor.map_map, Prod.mk.eta, id_map'] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource





/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.read_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.read_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.read_program_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.read_program_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.primitive_program_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.primitive_program_erased

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.primitive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.primitive_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.open_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.open_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_one

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_rejected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.program_parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageSource.opening_source
