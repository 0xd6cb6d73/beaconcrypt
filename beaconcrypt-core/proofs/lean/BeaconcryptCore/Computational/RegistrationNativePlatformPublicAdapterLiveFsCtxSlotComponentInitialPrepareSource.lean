-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentInitialSealSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialPrepareSource

/-! The complete literal first-record client restores the original full native callback in component mode, including checked overflow, arbitrary allocation Rust outcomes, reached P and every entered seal marker. Selected nonce reuse is not refused here. Concrete seal leaves discharge the local composition laws internally under original conversion/length contracts and incoming compiler prefix facts. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E I Reader Response : Type} {base : OracleSpec I}

private theorem kind_state_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Original Server marker/charge behavior retains full Native/provider/old receipts/root cache and all CTX state. -/
theorem record_kind_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((recordKind kind chargeKdf).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH kind chargeKdf).run
          (projectState key ctx.2.cache before)) := by
  cases chargeKdf <;>
    simp [recordKind, recordKindState, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
      kind_state_pure_apply, projectState, projectWord, projectNative, projectEnvironment, projectRecord]

/-- Every actual record-kind callback derives its complete post-prefix facts without a caller postcondition. -/
theorem record_kind_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Unit × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((recordKind kind chargeKdf).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [recordKind, StateT.run, simulateQ_pure, kind_state_pure_apply, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rcases held with ⟨domain, present, native, untouched⟩
  refine ⟨domain, present, ?_, untouched⟩
  have markers := Cache.local_post (A := List RegistrationWorldAgreement.RecordCall)
    (B := List RegistrationWorldAgreement.RecordCall) key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.recordRequests (fun _ calls => calls ++ [kind]) native.2
  cases chargeKdf
  · exact ⟨native.1, markers⟩
  · exact ⟨Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts)
      key before.1.1.server.world.world.primitive.2 before.1.1.server.world.world.primitive.1
      (fun _ counts => { counts with native := Function.update counts.native RawCtxMixedOwner.CallKind.kdf (counts.native .kdf + 1) }) native.1, markers⟩


private theorem slot_kind_run (before : State n source P KemSK) :
    (recordKind .seal false).run before = pure ((), recordKindState .seal false before) := rfl

private theorem slot_prefixed_run
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (header : Std.Array U8 8#usize) (application : Slice U8) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((wordPrepare decode allocation writer value (.Prefixed header application)).run before))).run ctx = (do
      let allocated ← (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before.1.1.platform)
      match allocated.1 with
      | .fail error => pure ((some (.fail error), recordKindState .seal false (commitPlatform allocated.2 before)), ctx)
      | .div => pure ((some .div, recordKindState .seal false (commitPlatform allocated.2 before)), ctx)
      | .ok none => pure ((some (.ok (.Err value.state.candidate.previous_state)),
          recordKindState .seal false (commitPlatform allocated.2 before)), ctx)
      | .ok (some bytes) =>
          (simulateQ (Component.source decode crypto key)
            (simulateQ (evaluateCells kdf world stop direction ordinal)
              ((wordSealing decode writer value bytes).run (commitPlatform allocated.2 before)))).run ctx) := by
  simp only [wordPrepare, StateT.run_bind, simulateQ_bind]
  rw [slot_platform_run]
  simp only [bind_map_left]
  apply bind_congr
  intro allocated
  cases allocated.1 with
  | fail error => simp only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_pure, simulateQ_pure]
  | div => simp only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_pure, simulateQ_pure]
  | ok reply =>
      cases reply <;> simp only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_pure, simulateQ_pure]

private theorem native_prefixed_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (previous : pqxdh.ServerState) (header : Std.Array U8 8#usize) (application : Slice U8)
    (next : Slice U8 → RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK) (RustM RegistrationServerRecordExecutor.Result))
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    simulateQ (CellService.impl kdf world stop + CellService.coins)
      ((NativeSeal.sourcePrepare (fun bytes capacity =>
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (allocation bytes capacity))
        previous (.Prefixed header application) next).run before) = (do
      let allocated ← (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before.1.1.platform)
      let reached := (({before.1.1 with platform := allocated.2}, before.1.2), before.2)
      match allocated.1 with
      | .fail error =>
          simulateQ (CellService.impl kdf world stop + CellService.coins) ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH .seal false >>= fun _ => pure (.fail error)).run reached)
      | .div =>
          simulateQ (CellService.impl kdf world stop + CellService.coins) ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH .seal false >>= fun _ => pure .div).run reached)
      | .ok none =>
          simulateQ (CellService.impl kdf world stop + CellService.coins) ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH .seal false >>= fun _ => pure (.ok (.Err previous))).run reached)
      | .ok (some bytes) => simulateQ (CellService.impl kdf world stop + CellService.coins) ((next bytes).run reached)) := by
  simp only [NativeSeal.sourcePrepare, StateT.run_bind, simulateQ_bind]
  rw [native_join_run]
  simp only [bind_map_left]
  apply bind_congr
  intro allocated
  cases allocated.1 with
  | fail error => simp only [StateT.run_bind, simulateQ_bind]
  | div => simp only [StateT.run_bind, simulateQ_bind]
  | ok reply =>
      cases reply with
      | none => simp only [StateT.run_bind, simulateQ_bind]
      | some bytes => rfl

private theorem kind_pure_source {A B : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (observe : A → B) (value : A) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => (observe result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          ((do recordKind .seal false; pure value).run before))).run ctx =
      simulateQ (CellService.impl kdf world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH .seal false >>=
          fun _ => pure (observe value)).run (projectState key ctx.2.cache before)) := by
  have compared := Component.record_kind_source decode crypto key kdf world stop direction ordinal .seal false before ctx
  have lifted := congrArg (fun work => (fun result => (observe value, result.1.2)) <$> work) compared
  simpa only [StateT.run_bind, StateT.run_pure, bind_pure_comp, simulateQ_map,
    StateT.run_map, Functor.map_map] using lifted

private theorem platform_same (before : State n source P KemSK) :
    commitPlatform before.1.1.platform before = before := by
  rcases before with ⟨⟨current, provider⟩, roots⟩
  cases current
  rfl

private def nativeResult (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (result : Result K) :
    Option (RustM RegistrationServerRecordExecutor.Result) :=
  result.map (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
    (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret))

private theorem prepare_source_of_seal
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : record_effects.SealPlaintextRequest) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (seal_source : ∀ (bytes : Slice U8) (platform : P),
      (fun result => (nativeResult interpret result.1.1, projectState key result.2.2.cache result.1.2)) <$>
        (simulateQ (Component.source decode setup.source.crypto key)
          (simulateQ (evaluateCells setup.source world stop direction ordinal)
            ((wordSealing decode writer value bytes).run (commitPlatform platform before)))).run ctx =
        (fun result => (some result.1, result.2)) <$>
          simulateQ (CellService.impl setup.source world stop + CellService.coins)
            ((nativeSealing setup codec writer interpret key value bytes).run
              (projectState key ctx.2.cache (commitPlatform platform before)))) :
    (fun result => (nativeResult interpret result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordPrepare decode allocation writer value plaintext).run before))).run ctx =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((NativeSeal.sourcePrepare (fun bytes capacity =>
            RegistrationNativePlatformPublicAdapterLiveFsHandleWord.platformWorkH (allocation bytes capacity))
            value.state.candidate.previous_state plaintext (nativeSealing setup codec writer interpret key value)).run
              (projectState key ctx.2.cache before)) := by
  cases plaintext with
  | Single bytes => simpa only [wordPrepare, NativeSeal.sourcePrepare, platform_same] using seal_source bytes before.1.1.platform
  | Prefixed header application =>
      rw [slot_prefixed_run, native_prefixed_run]
      simp only [map_bind]
      apply bind_congr
      intro allocated
      cases allocated.1 with
      | fail error =>
          have compared := kind_pure_source decode setup.source.crypto key setup.source world stop direction ordinal
            (nativeResult interpret) (some (.fail error)) (commitPlatform allocated.2 before) ctx
          simpa only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_pure, simulateQ_pure, map_pure,
            bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map, commit_platform_source,
            nativeResult, Option.map_some, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust] using compared
      | div =>
          have compared := kind_pure_source decode setup.source.crypto key setup.source world stop direction ordinal
            (nativeResult interpret) (some .div) (commitPlatform allocated.2 before) ctx
          simpa only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_pure, simulateQ_pure, map_pure,
            bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map, commit_platform_source,
            nativeResult, Option.map_some, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust] using compared
      | ok reply =>
          cases reply with
          | none =>
              have compared := kind_pure_source decode setup.source.crypto key setup.source world stop direction ordinal
                (nativeResult interpret) (some (.ok (.Err value.state.candidate.previous_state))) (commitPlatform allocated.2 before) ctx
              simpa only [StateT.run_bind, slot_kind_run, pure_bind, StateT.run_pure, simulateQ_pure, map_pure,
                bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map, commit_platform_source,
                nativeResult, Option.map_some, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust,
                RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] using compared
          | some bytes => simpa only [commit_platform_source] using seal_source bytes allocated.2

variable [primitive : AdapterSealPrimitive.Operations]

/-- Literal Initial.client on known material equals the complete original native callback in component mode; actual P and all source/failure fields are retained from only the incoming local prefix. -/
theorem initial_client_known_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (material : ratchet.RatchetMaterial) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before) :
    (fun result => (result.1.1.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret)),
      projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer {value with material := .known material}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformSourceRecord.fromAeadWithHash
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key
              {value with material := .known material})).run (projectState key ctx.cache before)) := by
  rw [client_word_run, native_from_aead setup codec view converted failure length allocation erased writer]
  unfold nativePreparation
  apply prepare_source_of_seal setup codec decode world stop direction ordinal allocation writer interpret key
    {value with material := .known material} _ before (next, ctx)
  intro bytes platform
  exact initial_sealing_known_source setup codec decode world stop direction ordinal writer interpret key value material bytes
    (commitPlatform platform before) next ctx (commit_platform_prefix key (next, ctx) platform before held)

/-- Literal Initial.client on selected material equals the full original native callback without nonce admission or freshness, including every fallible allocation branch. -/
theorem initial_client_hidden_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat)
    (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (interpret : K → ratchet.concrete.ConcreteRatchetKernel) (key : CtxKey)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (nonce : CtxNonce) (before : State n source P KemSK)
    (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key (next, ctx) before)
    :
    (fun result => (result.1.1.map
      (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.nativeResponse interpret)),
      projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((wordClient decode allocation writer {value with material := .hidden nonce}).run before))).run (next, ctx) =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformSourceRecord.fromAeadWithHash
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.sealingH setup codec view failure allocation)
            (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordHashH setup codec erased)
            (nativeWriter writer) (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.native interpret key
              {value with material := .hidden nonce})).run (projectState key ctx.cache before)) := by
  rw [client_word_run, native_from_aead setup codec view converted failure length allocation erased writer]
  unfold nativePreparation
  apply prepare_source_of_seal setup codec decode world stop direction ordinal allocation writer interpret key
    {value with material := .hidden nonce} _ before (next, ctx)
  intro bytes platform
  exact initial_sealing_hidden_source setup codec decode world stop direction ordinal writer interpret key value nonce bytes
    (commitPlatform platform before) next ctx (commit_platform_prefix key (next, ctx) platform before held)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_kind_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_kind_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_kind_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_kind_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_hidden_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_hidden_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_kind_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_known_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_word_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_known_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_hidden_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_sealing_hidden_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.slot_platform_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_hidden_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_from_aead,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.native_join_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.initial_client_hidden_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.word_client_hidden_fresh_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh]
