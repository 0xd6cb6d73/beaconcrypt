-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService
/-! The whole opaque sealing leaf has its exact source cache marginal on every input. Nonce reuse remains an explicit analysis stop; it is not assumed absent. Known-key aliases use the unchanged unchecked source seal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open RawCtxSelectedMessageSealing (SealResult selectedNative)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSealing (call)
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls (payloadWriter)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (decoder)
open AdaptiveCtxSharedModes (canonicalProjection)

/-- Only an admitted selected-key seal checks the actual selected nonce-attempt history. -/
noncomputable def repeated (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) : Bool := by
  classical
  exact if input.context.associatedData.length = 151 then
    match input.material with
    | .hidden nonce => decide (nonce ∈ (canonicalProjection (before.selected, before.cache)).ctx.usedNonces)
    | .known _ => false
  else false

/-- All actual sealing branches are preserved; there is no nonce-freshness or AD-width premise. -/
theorem call_cache (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (crypto : Pqxdh.Crypto) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (call crypto payloadWriter input)).run before =
      if repeated input before then pure (SealResult.repeatedNonce, before.cache)
      else (fun result => (SealResult.completed result.1, result.2)) <$>
        (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto payloadWriter)
          (RawCtxSourceSeal.sealInput (RawCtxInterpretedArguments.toSealInput
            (RawCtxInterpretedArguments.mapInput (interpret key) input))))).run before.cache := by
  classical
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | known material =>
    have never : repeated ⟨.known material, sequence, context⟩ before = false := by
      unfold repeated
      split <;> rfl
    rw [never]
    simp only [Bool.false_eq_true, ite_false]
    exact RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source decoder crypto key payloadWriter material sequence context before
  | hidden nonce =>
    by_cases width : context.associatedData.length = 151
    · by_cases used : nonce ∈ (canonicalProjection (before.selected, before.cache)).ctx.usedNonces
      · simp only [repeated, width, ite_true, used, decide_true]
        have stopped := congrArg (Functor.map (fun result : SealResult × AdaptiveCtxCanonical.CanonicalState =>
          (result.1, result.2.ctx.cache)))
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat decoder crypto key payloadWriter nonce sequence context width before used)
        simpa only [Functor.map_map, map_pure, Prod.map_def, id_eq,
          canonicalProjection, AdaptiveCtxSharedHash.install] using stopped
      · simp only [repeated, width, ite_true, used, decide_false, Bool.false_eq_true, ite_false]
        exact RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_source decoder crypto key payloadWriter nonce sequence context width before used
    · simp only [repeated, width, ite_false, Bool.false_eq_true, call,
        RawCtxSelectedMessageSealing.selected]
      rw [RawCtxCanonicalSeal.sealInput_invalid crypto payloadWriter
        (RawCtxInterpretedArguments.toSealInput (RawCtxInterpretedArguments.mapInput (interpret key)
          ⟨.hidden nonce, sequence, context⟩)) width]
      simp only [_root_.dite_false, simulateQ_pure, StateT.run_pure, map_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.call_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.call_cache

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.call_cache includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source, BeaconcryptCore.Computational.RawCtxCanonicalSeal.sealInput_invalid]
