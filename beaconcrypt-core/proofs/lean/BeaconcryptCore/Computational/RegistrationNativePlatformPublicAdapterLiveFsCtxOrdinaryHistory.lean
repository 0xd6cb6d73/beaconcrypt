-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing
/-! The ordinary source projection retains the selected nonce-attempt history and authoritative cache. These are the private state coordinates that affect later CTX replies; the remaining canonical instrumentation is passive. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening (call)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (decoder)
open RawCtxSelectedMessageOpening (entry retain)
open AdaptiveCtxSharedModes (canonicalProjection)

/-- The single authoritative private cache and actual selected-key nonce history. -/
def project (before : AdaptiveCtxDynamicKnownKeys.SourceState) : List NonceOutput × CtxRomAuth.CtxRO.QueryCache :=
  (before.selected.1.usedNonces, before.cache)

private theorem retained_opening (slot : Nat) (material : Slot)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (target : CtxUnclaimedAcceptance.Target)
    (cache : CtxRomAuth.CtxRO.QueryCache) :
    project (retain slot material before
      (RawCtxCanonicalOpening.afterOpening (canonicalProjection (entry slot material before)) target cache)) =
      (before.selected.1.usedNonces, cache) := by
  cases material <;> rfl

private theorem entered_cache (slot : Nat) (material : Slot)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (canonicalProjection (entry slot material before)).ctx.cache = before.cache := rfl

/-- Opening never consumes a sealing nonce and keeps exactly the original native result/cache on every input. -/
theorem opening (slot : Nat) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (crypto : Pqxdh.Crypto) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (call slot input)).run before =
      (fun result => (result.1, (before.selected.1.usedNonces, result.2))) <$>
        (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxSourceOpen.romAdapter crypto)
          (RawCtxSourceOpen.openInput (RawCtxInterpretedArguments.toOpenInput
            (RawCtxInterpretedArguments.mapInput (interpret key) input))))).run before.cache := by
  by_cases width : input.context.associatedData.length = 151
  · cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
    | none =>
      obtain ⟨opaqueResult, native⟩ := RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source slot key input crypto (Or.inl parsed)
      rw [opaqueResult, native]
      simp only [simulateQ_pure, StateT.run_pure, map_pure, project, Prod.map_def, id_eq]
    | some slices =>
      have actual := congrArg (Functor.map (Prod.map id project))
        (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source slot key input crypto before width slices parsed)
      simp only [RawCtxCanonicalOpening.sourceOpening, bind_pure_comp, Functor.map_map,
        Prod.map_def, id_eq, retained_opening] at actual
      rw [entered_cache] at actual
      exact actual
  · obtain ⟨opaqueResult, native⟩ := RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source slot key input crypto (Or.inr width)
    rw [opaqueResult, native]
    simp only [simulateQ_pure, StateT.run_pure, map_pure, project, Prod.map_def, id_eq]

/-- Known-material local sealing never consumes the selected key's nonce history, including byte aliases. -/
theorem known_sealing (key : RootOutput) (material : RatchetMaterial) (sequence : Std.U64)
    (context : RawCtxSourceSend.SealContext) (crypto : Pqxdh.Crypto)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter ⟨.known material, sequence, context⟩)).run before =
      (fun result => (RawCtxSelectedMessageSealing.SealResult.completed result.1, (before.selected.1.usedNonces, result.2))) <$>
        (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter)
          (RawCtxSourceSeal.sealInput ⟨material, sequence, context⟩))).run before.cache := by
  have stable : Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter ⟨.known material, sequence, context⟩)).run before =
      (fun result => (result.1, (before.selected.1.usedNonces, result.2.cache))) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter ⟨.known material, sequence, context⟩)).run before := by
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call, simulateQ_map, StateT.run_map,
      RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.program_source,
      RawCtxSelectedMessageSealing.known_complete, Functor.map_map,
      Prod.map_def, id_eq, project, RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.install,
      AdaptiveCtxSharedModes.replaceShared]
  have cached := congrArg (Functor.map (fun result : RawCtxSelectedMessageSealing.SealResult × CtxRomAuth.CtxRO.QueryCache =>
    (result.1, (before.selected.1.usedNonces, result.2))))
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source decoder crypto key
      RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter material sequence context before)
  apply stable.trans
  simpa only [Functor.map_map] using cached

/-- A reached first selected nonce is installed before optional frame publication, with the exact native payload/cache distribution. -/
theorem selected_sealing (key : RootOutput) (nonce : NonceOutput) (sequence : Std.U64)
    (context : RawCtxSourceSend.SealContext) (crypto : Pqxdh.Crypto)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (width : context.associatedData.length = 151)
    (fresh : nonce ∉ before.selected.1.usedNonces) :
    Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter ⟨.hidden nonce, sequence, context⟩)).run before =
      (fun result => (RawCtxSelectedMessageSealing.SealResult.completed result.1, (nonce :: before.selected.1.usedNonces, result.2))) <$>
        (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter)
          (RawCtxSourceSeal.sealInput (RawCtxSelectedMessageSealing.selectedNative key nonce sequence context)))).run before.cache := by
  have canonical := congrArg (Functor.map (fun result : RawCtxSelectedMessageSealing.SealResult × AdaptiveCtxCanonical.CanonicalState =>
      (result.1, (result.2.ctx.usedNonces, result.2.ctx.cache))))
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.canonical_source decoder crypto key
      (RawCtxSelectedMessageSealing.selected RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter nonce sequence context) before)
  rw [RawCtxSelectedMessageSealing.selected_fresh decoder crypto key
    RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter nonce sequence context width
    (canonicalProjection (before.selected, before.cache)) fresh] at canonical
  rw [RawCtxCanonicalSeal.sealInput_typed crypto RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter
    (RawCtxSelectedMessageSealing.selectedNative key nonce sequence context) width,
    (RawCtxSelectedMessageSealing.selected_input key nonce sequence context width).1,
    (RawCtxSelectedMessageSealing.selected_input key nonce sequence context width).2]
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call,
    simulateQ_bind, simulateQ_pure, simulateQ_map, StateT.run_bind, StateT.run_pure, StateT.run_map,
    map_bind, map_pure, bind_pure_comp, Functor.map_map, Prod.map_def, id_eq, project,
    canonicalProjection, AdaptiveCtxSharedHash.install, RawCtxSelectedMessageSealing.afterSeal,
    CtxRomAuth.CtxHandlerState.addSeal, RawCtxCanonicalSeal.recordFrame,
    RawCtxSelectedMessageSealing.selectedInput, RawCtxSelectedMessageSealing.selectedNative] using canonical

/-- Only an admitted selected seal consumes a selected nonce; known material remains unchecked. -/
def afterNonces (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (used : List NonceOutput) : List NonceOutput :=
  match input.material with
  | .known _ => used
  | .hidden nonce => if input.context.associatedData.length = 151 then nonce :: used else used

/-- The complete selected/known sealing transition preserves the exact private nonce/cache state, including its explicit reuse stop. -/
theorem sealing (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (crypto : Pqxdh.Crypto) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    Prod.map id project <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key)
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter input)).run before =
      if RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated input before then
        pure (RawCtxSelectedMessageSealing.SealResult.repeatedNonce, project before)
      else (fun result => (RawCtxSelectedMessageSealing.SealResult.completed result.1,
          (afterNonces input before.selected.1.usedNonces, result.2))) <$>
        (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxCanonicalSeal.romAdapter crypto
          RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter)
          (RawCtxSourceSeal.sealInput (RawCtxInterpretedArguments.toSealInput
            (RawCtxInterpretedArguments.mapInput (interpret key) input))))).run before.cache := by
  classical
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | known material =>
    have never : RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated ⟨.known material, sequence, context⟩ before = false := by
      unfold RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated
      split <;> rfl
    rw [never]
    simp only [Bool.false_eq_true, ite_false, afterNonces]
    exact known_sealing key material sequence context crypto before
  | hidden nonce =>
    by_cases width : context.associatedData.length = 151
    · by_cases used : nonce ∈ before.selected.1.usedNonces
      · simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated,
          canonicalProjection, AdaptiveCtxSharedHash.install, width, ite_true, used, decide_true]
        have stopped := congrArg (Functor.map (fun result : RawCtxSelectedMessageSealing.SealResult × AdaptiveCtxCanonical.CanonicalState =>
          (result.1, (result.2.ctx.usedNonces, result.2.ctx.cache))))
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat decoder crypto key
            RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter nonce sequence context width before used)
        simpa only [Functor.map_map, map_pure, Prod.map_def, id_eq, project,
          canonicalProjection, AdaptiveCtxSharedHash.install] using stopped
      · simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated,
          canonicalProjection, AdaptiveCtxSharedHash.install, width, ite_true, used, decide_false,
          Bool.false_eq_true, ite_false, afterNonces]
        exact selected_sealing key nonce sequence context crypto before width used
    · simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinarySealing.repeated,
        width, ite_false, Bool.false_eq_true, RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call,
        RawCtxSelectedMessageSealing.selected, afterNonces]
      rw [RawCtxCanonicalSeal.sealInput_invalid crypto RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter
        (RawCtxInterpretedArguments.toSealInput (RawCtxInterpretedArguments.mapInput (interpret key)
          ⟨.hidden nonce, sequence, context⟩)) width]
      simp only [_root_.dite_false, simulateQ_pure, StateT.run_pure, map_pure, project, Prod.map_def, id_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.known_sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.known_sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.selected_sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.selected_sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.afterNonces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.afterNonces

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.sealing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.opening includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source, BeaconcryptCore.Computational.RawCtxCanonicalOpening.sourceOpening]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.known_sealing includes [BeaconcryptCore.Computational.RawCtxSelectedMessageSealing.known_complete, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.known_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.selected_sealing includes [BeaconcryptCore.Computational.RawCtxSelectedMessageSealing.selected_fresh, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSelectedTransport.canonical_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.sealing includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.known_sealing, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryHistory.selected_sealing, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.selected_repeat]
