-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealOpenSource
/-! Actual selected raw calls use the same public replay quotient inside the complete charged World/reduction interpreter. Reply bytes are projected only at the protocol-specific corrected Finish consumer; native counters, known histories and all replay/cache effects remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation (SourceState project source ideal)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (payloadView)
variable {n : Nat}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Every actual selected raw query, including malformed, modified and replayed bytes, has the exact public reply quotient and complete original World/reduction/cache poststate. -/
theorem raw_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (bytes : Pqxdh.Bytes) (before : SourceState n) :
    Prod.map (Option.map payloadView) project <$>
      (source decode crypto (.inr (.inl (.inr bytes)))).run before =
      (ideal decode (.inr (.openRecord bytes))).run (project before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source decode (.inr bytes) before.2.2
  have mapped := congrArg (Functor.map (fun result =>
    (result.1,(RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.chargePublic (.openRecord bytes) result.1 before.1,
      (before.2.1,result.2))))) actual
  simp only [source, RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.component,
    ideal, RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageEvaluation.publicComponent,
    QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.source,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.publicHandler,
    AdaptiveCtxDynamicKnownKeys.reductionImpl,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordSource.publicReduction,
    AdaptiveCtxSharedTarget.nextPublic, simulateQ_spec_query, simulateQ_map,
    bind_pure_comp, Functor.map_map, map_apply,
    project, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageSource.chargePublic,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.command,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.reply] at mapped ⊢
  convert mapped using 1

/-- The actual corrected selected Finish executes inside the full source World/reduction state and has the same complete public ideal result, counters and replay history on every malformed or modified response. -/
theorem client_source (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (nonce : CtxNonce)
    (seed : PqxdhRecordLiftSeed.Seed) (before : SourceState n) :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.publicFinish project <$>
      (simulateQ (source decode crypto)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed))).run before =
      (simulateQ (ideal decode)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client descriptor nonce seed))).run (project before) := by
  rw [← RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.selected]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.ordinary
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.client
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
    (PqxdhRefinement.absBytes descriptor.binding.associated_data) (RegistrationBeaconBoundSource.frame descriptor)
  · simp only [dite_eq_left valid]
    split
    · simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map,
        RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.publicFinish]
    · rename_i slices parsed
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (RegistrationBeaconBoundSource.frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      have actual := raw_source decode crypto (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target) before
      have observed := congrArg (Functor.map (Prod.map
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.complete descriptor seed) id)) actual
      simp only [simulateQ_map, StateT.run_map, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
        RawCtxSelectedSealConsumer.liftSelected,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.ctx,
        Functor.map_map, Prod.map, id_eq,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealFinish.finish_source, target] at observed ⊢
      convert observed using 1
      rfl
  · simp only [dite_eq_right valid, simulateQ_pure, StateT.run_pure, map_pure, Prod.map,
      RegistrationNativePlatformPublicAdapterInitialPayloadReceiver.publicFinish]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening.raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening.raw_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageOpening.client_source
