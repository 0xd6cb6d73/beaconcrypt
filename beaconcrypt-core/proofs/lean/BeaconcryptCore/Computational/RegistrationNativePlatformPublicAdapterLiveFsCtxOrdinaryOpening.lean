-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService
/-! Every opaque ordinary opening has the exact actual native result and authoritative cache. Frame and AD admission are discharged by its own branches, with known/selected key aliases retained. Native audit counters remain private and are erased only in this observation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf RawCtxSelectedMessageKey
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening (call)
open RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope (decoder)
open RawCtxSelectedMessageOpening (entry retain)
variable {I KemSK Reader Response : Type} {base : OracleSpec I}

private theorem retained_cache (slot : Nat) (material : Slot)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (after : AdaptiveCtxCanonical.CanonicalState) :
    (retain slot material before after).cache = after.ctx.cache := by
  cases material <;> rfl

private theorem entered_cache (slot : Nat) (material : Slot)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (AdaptiveCtxSharedModes.canonicalProjection (entry slot material before)).ctx.cache = before.cache := rfl

/-- This projection covers all primitive inputs; parsing, width checks and malformed rejection are internal. -/
theorem call_cache (slot : Nat) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (crypto : Pqxdh.Crypto) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder crypto key) (call slot input)).run before =
      (simulateQ CtxRomAuth.ctxRandomOracle (simulateQ (RawCtxSourceOpen.romAdapter crypto)
        (RawCtxSourceOpen.openInput (RawCtxInterpretedArguments.toOpenInput
          (RawCtxInterpretedArguments.mapInput (interpret key) input))))).run before.cache := by
  by_cases width : input.context.associatedData.length = 151
  · cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
    | none =>
      obtain ⟨opaqueResult, native⟩ := RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source slot key input crypto (Or.inl parsed)
      rw [opaqueResult, native]
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
    | some slices =>
      have actual := congrArg (Functor.map (fun result => (result.1, result.2.cache)))
        (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source slot key input crypto before width slices parsed)
      simp only [Functor.map_map, retained_cache] at actual
      have original := RawCtxCanonicalOpening.sourceOpening_cache_projection crypto
        (RawCtxInterpretedArguments.toOpenInput (RawCtxInterpretedArguments.mapInput (interpret key) input))
        (RawCtxCanonicalOpening.selectedTarget
          (RawCtxInterpretedArguments.toOpenInput (RawCtxInterpretedArguments.mapInput (interpret key) input)) slices parsed width)
        (AdaptiveCtxSharedModes.canonicalProjection (entry slot input.material before))
      rw [entered_cache] at original
      exact actual.trans original
  · obtain ⟨opaqueResult, native⟩ := RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source slot key input crypto (Or.inr width)
    rw [opaqueResult, native]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- The literal ordinary native opening, including every conditional AEAD attempt, yields this exact result/cache marginal under its original audit. -/
theorem native_source (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (slot : Nat) (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : AdaptiveCtxDynamicKnownKeys.SourceState) (counts : PqxdhRecordLiftWorld.Counts) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true decoder setup.source.crypto key) (call slot input)).run before =
      Prod.map id Prod.snd <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.actual setup codec)
          (RawCtxSourceOpen.openInput (RawCtxInterpretedArguments.toOpenInput
            (RawCtxInterpretedArguments.mapInput (interpret key) input)))).run (counts, before.cache) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.program,
    RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_program]
  exact call_cache slot key input setup.source.crypto before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.call_cache' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.call_cache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.call_cache includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.rejected_source, BeaconcryptCore.Computational.RawCtxCanonicalOpening.sourceOpening_cache_projection]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.native_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryNativeOpen.cache_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryOpening.call_cache]
