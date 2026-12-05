-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialResponseSource

/-! Literal initial-client results recover the original private-payload source wrapper with its complete opaque advanced kernel and every reached Word field. The response identity is derived from actual constructors, not from an injective rendering or caller kernel/source condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K L E I Reader Response : Type} {base : OracleSpec I}

private theorem client_views
    (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (project : K → L) (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((wordClient decode allocation writer value).run before))).run ctx =
    (fun result => (restoreResult project value.kernel result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((wordClient decode allocation writer value).run before))).run ctx := by
  have lifted := congrArg (fun (work : ServiceM n source P KemSK (Result L)) =>
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal) (work.run before))).run ctx)
    (word_client_result_restore project decode allocation writer value)
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map] using lifted

variable [primitive : AdapterSealPrimitive.Operations]

/-- Actual known-slot Initial.client restores the original private-payload callback and complete opaque source kernel in either mode, with all failures and reached state retained. -/
theorem word_client_private_known_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (real : Bool) (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (project : K → L) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (material : ratchet.RatchetMaterial) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before) :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source real decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer {value with material := .known material}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (sourcePending project key {value with material := .known material})).run
              (projectState key ctx.cache before)) := by
  rw [client_views real decode setup.source.crypto key setup.source world stop direction ordinal project allocation writer
    {value with material := .known material} before (next, ctx)]
  rw [native_private_from_aead setup codec view converted failure length allocation erased writer project key
    {value with material := .known material}]
  have raw := word_client_known_source setup codec view converted failure length real decode world stop direction ordinal
    allocation erased writer (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)
    key value material before next ctx held
  rw [native_from_aead setup codec view converted failure length allocation erased writer] at raw
  have lifted := congrArg (fun work => (fun result =>
    (result.1.map (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project value.kernel))), result.2)) <$> work) raw
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, restoreResult, Option.map_map,
    Option.map_some, Function.comp_def] using lifted

/-- The local fresh selected initial client restores the full original private-payload callback and opaque source kernel; initialized nonce stopping must supply freshness internally. -/
theorem word_client_private_hidden_fresh_source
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
    (fresh : nonce ∉ ctx.selected.1.usedNonces) :
    (fun result => (projectResult project result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Known.source true decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer {value with material := .hidden nonce}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (sourcePending project key {value with material := .hidden nonce})).run
              (projectState key ctx.cache before)) := by
  rw [client_views true decode setup.source.crypto key setup.source world stop direction ordinal project allocation writer
    {value with material := .hidden nonce} before (next, ctx)]
  rw [native_private_from_aead setup codec view converted failure length allocation erased writer project key
    {value with material := .hidden nonce}]
  have raw := word_client_hidden_fresh_source setup codec view converted failure length decode world stop direction ordinal
    allocation erased writer (fun _ => RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.emptyKernel)
    key value nonce before next ctx held fresh
  rw [native_from_aead setup codec view converted failure length allocation erased writer] at raw
  have lifted := congrArg (fun work => (fun result =>
    (result.1.map (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
      (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.response (project value.kernel))), result.2)) <$> work) raw
  simpa only [StateT.run_map, simulateQ_map, Functor.map_map, restoreResult, Option.map_map,
    Option.map_some, Function.comp_def] using lifted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_hidden_fresh_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_hidden_fresh_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_known_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_result_restore]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_private_from_aead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_hidden_fresh_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_hidden_fresh_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_result_restore]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_private_known_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotNative.fromAead_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSealLower.sealing]
