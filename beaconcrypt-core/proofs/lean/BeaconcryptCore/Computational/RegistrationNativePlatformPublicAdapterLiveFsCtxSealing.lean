-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport
import BeaconcryptCore.Computational.RawCtxSelectedMessageSealing
/-! Actual selected material seals through the ordinary one-key challenger and keeps nonce reuse as an explicit stop. Known material performs its exact local seal with the same shared ROM. The original writer outcome is retained after the inner seal has consumed its nonce. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxSharedModes
open RawCtxSelectedMessageSealing (SealResult selected selectedNative)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport (embed canonical_source)

/-- The selected key never occurs in the executable sealing adapter, and known material retains ordinary local evaluation. -/
noncomputable def call (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec SealResult :=
  match input.material with
  | .hidden nonce => simulateQ embed (selected writer nonce input.sequence input.context)
  | .known material => SealResult.completed <$> simulateQ embed
      (RawCtxSelectedMessageSealing.known crypto writer ⟨material, input.sequence, input.context⟩)

/-- Before nonce reuse, the actual selected seal and writer result equal the source operation on the full shared cache. -/
theorem selected_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : Std.U64)
    (context : RawCtxSourceSend.SealContext) (width : context.associatedData.length = 151)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (fresh : nonce ∉ (canonicalProjection (before.selected, before.cache)).ctx.usedNonces) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
        (call crypto writer ⟨.hidden nonce, sequence, context⟩)).run before =
      (fun result => (SealResult.completed result.1, result.2)) <$>
        (simulateQ ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto writer)
          (RawCtxSourceSeal.sealInput (selectedNative key nonce sequence context)))).run before.cache := by
  have mapped := congrArg (Functor.map (fun result => (result.1, result.2.ctx.cache)))
    (canonical_source decode crypto key (selected writer nonce sequence context) before)
  have original := RawCtxSelectedMessageSealing.selected_source decode crypto key writer nonce sequence context width
    (canonicalProjection (before.selected, before.cache)) fresh
  have joined := mapped.trans original
  simpa only [call, Functor.map_map, Prod.map_def, id_eq, canonicalProjection, AdaptiveCtxSharedHash.install] using joined

/-- A successful inner selected seal records the nonce and seal even when the actual writer returns None. -/
theorem selected_ledger (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : Std.U64)
    (context : RawCtxSourceSend.SealContext) (width : context.associatedData.length = 151)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (fresh : nonce ∉ (canonicalProjection (before.selected, before.cache)).ctx.usedNonces)
    (result : SealResult × AdaptiveCtxDynamicKnownKeys.SourceState)
    (supported : result ∈ support ((simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
      (call crypto writer ⟨.hidden nonce, sequence, context⟩)).run before)) :
    (canonicalProjection (result.2.selected, result.2.cache)).ctx.usedNonces =
        nonce :: (canonicalProjection (before.selected, before.cache)).ctx.usedNonces ∧
      (canonicalProjection (result.2.selected, result.2.cache)).rawAttempts =
        (canonicalProjection (before.selected, before.cache)).rawAttempts ∧
      (canonicalProjection (result.2.selected, result.2.cache)).ctx.successfulSeals.length =
        (canonicalProjection (before.selected, before.cache)).ctx.successfulSeals.length + 1 := by
  have reached : (result.1, canonicalProjection (result.2.selected, result.2.cache)) ∈ support
      (Prod.map id (fun after => canonicalProjection (after.selected, after.cache)) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
          (call crypto writer ⟨.hidden nonce, sequence, context⟩)).run before) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ supported
  change (result.1, canonicalProjection (result.2.selected, result.2.cache)) ∈ support
      (Prod.map id (fun after => canonicalProjection (after.selected, after.cache)) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
          (simulateQ embed (selected writer nonce sequence context))).run before) at reached
  rw [canonical_source] at reached
  exact RawCtxSelectedMessageSealing.selected_ledger decode crypto key writer nonce sequence context width
    (canonicalProjection (before.selected, before.cache)) fresh _ reached

/-- Known material performs the original unchecked local seal, including equal selected-key bytes and writer failure, using the same shared ROM. -/
theorem known_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (material : RatchetMaterial) (sequence : Std.U64)
    (context : RawCtxSourceSend.SealContext) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
        (call crypto writer ⟨.known material, sequence, context⟩)).run before =
      (fun result => (SealResult.completed result.1, result.2)) <$>
        (simulateQ ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto writer)
          (RawCtxSourceSeal.sealInput ⟨material, sequence, context⟩))).run before.cache := by
  have same := RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source true decode crypto key
    (RawCtxSelectedMessageSealing.known crypto writer ⟨material, sequence, context⟩) before
  have mapped := congrArg (Functor.map (fun result => (SealResult.completed result.1, result.2.cache))) same
  have original := RawCtxSelectedMessageSealing.known_source true decode crypto key writer
    ⟨material, sequence, context⟩ (before.selected, before.cache)
  have observed := congrArg (Functor.map (fun result => (SealResult.completed result.1, result.2))) original
  simp only [Functor.map_map] at observed
  have joined := mapped.trans (by simpa only [Functor.map_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.install] using observed)
  simpa only [call, simulateQ_map, StateT.run_map, Functor.map_map] using joined

/-- Actual selected-nonce reuse is an explicit stop with unchanged canonical history, distinct from native writer failure. -/
theorem selected_repeat (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : Std.U64)
    (context : RawCtxSourceSend.SealContext) (width : context.associatedData.length = 151)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (used : nonce ∈ (canonicalProjection (before.selected, before.cache)).ctx.usedNonces) :
    Prod.map id (fun after => canonicalProjection (after.selected, after.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
        (call crypto writer ⟨.hidden nonce, sequence, context⟩)).run before =
      pure (SealResult.repeatedNonce, canonicalProjection (before.selected, before.cache)) := by
  change Prod.map id (fun after => canonicalProjection (after.selected, after.cache)) <$>
    (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decode crypto key)
      (simulateQ embed (selected writer nonce sequence context))).run before = _
  rw [canonical_source]
  exact RawCtxSelectedMessageSealing.selected_repeat decode crypto key writer nonce sequence context width
    (canonicalProjection (before.selected, before.cache)) used

#guard_full_output_values selected_source includes [canonical_source, RawCtxSelectedMessageSealing.selected_source]
#guard_full_output_values selected_ledger includes [canonical_source, RawCtxSelectedMessageSealing.selected_ledger]
#guard_full_output_values call excludes [RawCtxSelectedMessageKey.interpret]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source, BeaconcryptCore.Computational.RawCtxSelectedMessageSealing.known_source]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat includes [BeaconcryptCore.Computational.RawCtxSelectedMessageSealing.selected_repeat]
