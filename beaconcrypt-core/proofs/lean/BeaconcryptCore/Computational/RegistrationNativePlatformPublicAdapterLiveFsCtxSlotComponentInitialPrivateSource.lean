-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialPrepareSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialPrivateSource

/-! The literal component initial client restores the original private-payload callback for every material constructor, including selected reused nonces and ordinary byte aliases. Actual constructors recover the complete opaque advanced kernel and every reached Word field under the original conversion/length contracts and local incoming compiler prefix; no source, freshness or injectivity certificate is supplied by a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K L E I Reader Response : Type} {base : OracleSpec I}

private theorem client_views
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (project : K → L) (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((wordClient decode allocation writer value).run before))).run ctx =
    (fun result => (restoreResult project value.kernel result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((wordClient decode allocation writer value).run before))).run ctx := by
  have lifted := congrArg (fun (work : ServiceM n source P KemSK (Result L)) =>
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal) (work.run before))).run ctx)
    (word_client_result_restore project decode allocation writer value)
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map] using lifted

variable [primitive : AdapterSealPrimitive.Operations]

/-- Actual known-slot Initial.client restores the original private-payload callback and complete opaque source kernel in component mode, with all failures and reached state retained. -/
private theorem private_known_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (project : K → L) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (material : ratchet.RatchetMaterial) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before) :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer {value with material := .known material}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (sourcePending project key {value with material := .known material})).run
              (projectState key ctx.cache before)) := by
  rw [client_views decode setup.source.crypto key setup.source world stop direction ordinal project allocation writer
    {value with material := .known material} before (next, ctx)]
  rw [native_private_from_aead setup codec view converted failure length allocation erased writer project key
    {value with material := .known material}]
  have raw := initial_client_known_source setup codec view converted failure length decode world stop direction ordinal
    allocation erased writer (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)
    key value material before next ctx held
  rw [native_from_aead setup codec view converted failure length allocation erased writer] at raw
  have lifted := congrArg (fun work => (fun result =>
    (result.1.map (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project value.kernel))), result.2)) <$> work) raw
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, restoreResult, Option.map_map,
    Option.map_some, Function.comp_def] using lifted

/-- Selected component material restores the full original private-payload callback and opaque source kernel without nonce admission or freshness. -/
private theorem private_hidden_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (project : K → L) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (nonce : CtxNonce) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before)
    :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer {value with material := .hidden nonce}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (sourcePending project key {value with material := .hidden nonce})).run
              (projectState key ctx.cache before)) := by
  rw [client_views decode setup.source.crypto key setup.source world stop direction ordinal project allocation writer
    {value with material := .hidden nonce} before (next, ctx)]
  rw [native_private_from_aead setup codec view converted failure length allocation erased writer project key
    {value with material := .hidden nonce}]
  have raw := initial_client_hidden_source setup codec view converted failure length decode world stop direction ordinal
    allocation erased writer (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)
    key value nonce before next ctx held
  rw [native_from_aead setup codec view converted failure length allocation erased writer] at raw
  have lifted := congrArg (fun work => (fun result =>
    (result.1.map (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project value.kernel))), result.2)) <$> work) raw
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, restoreResult, Option.map_map,
    Option.map_some, Function.comp_def] using lifted


/-- Every actual initial material restores the literal original private-payload source with its complete opaque kernel and full reached Word. -/
theorem initial_private_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (project : K → L) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before) :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer value).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (sourcePending project key value)).run
              (projectState key ctx.cache before)) := by
  cases materialEq : value.material with
  | known material =>
      have restored : {value with material := .known material} = value := by
        rw [← materialEq]
      have compared := private_known_source setup codec view converted failure length decode world stop direction ordinal
        allocation erased writer project key value material before next ctx held
      simpa only [restored] using compared
  | hidden nonce =>
      have restored : {value with material := .hidden nonce} = value := by
        rw [← materialEq]
      have compared := private_hidden_source setup codec view converted failure length decode world stop direction ordinal
        allocation erased writer project key value nonce before next ctx held
      simpa only [restored] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_private_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_private_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_private_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_known_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_hidden_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_private_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_result_restore,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_private_from_aead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_private_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_hidden_fresh_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.fromAead_source]
