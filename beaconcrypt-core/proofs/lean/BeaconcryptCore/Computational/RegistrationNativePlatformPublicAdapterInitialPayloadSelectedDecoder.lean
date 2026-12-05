-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource
/-! The current selected-key source client accepts one fixed key-free decoder for all reached opening contexts. Sealing and probabilistic writer work preserve exactly the same complete component state regardless of that decoder. This permits a common private target framing for initial registration and ordinary records, without a selected-key argument or a whole-run equality premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {P A : Type}

private theorem state_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

private theorem state_lift_apply {X S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (monadLift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem coin_step (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (query : unifSpec.Domain) (before : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) (PqxdhServerAuthCtxAmbient.coin query)).run before =
      (fun value => (value, before)) <$> (unifSpec.query query : ProbComp _) := by
  simp [PqxdhServerAuthCtxAmbient.coin, sourceImpl, AdaptiveCtxSharedModes.localImpl,
    AdaptiveCtxSharedHash.localImpl, AdaptiveCtxSharedHash.hashImpl, StateT.run, state_map_apply, state_lift_apply]

/-- Arbitrary actual probabilistic work forwards unchanged for the one fixed decoder, retaining every selected/known history and the shared cache. -/
theorem source_coins (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (work : ProbComp A) (before : SourceState) :
    (simulateQ (sourceImpl true decode crypto key) (simulateQ PqxdhServerAuthCtxAmbient.coin work)).run before =
      (fun value => (value, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure answer => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [coin_step, bind_map_left]
    apply bind_congr
    intro reply
    exact ih reply before

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

/-- A fresh selected initial seal runs the exact current writer on the same P state for any one fixed key-free decoder. -/
theorem client_fresh (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) (previous : P) (before : SourceState)
    (fresh : input.nonce ∉ before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run previous)).run before = (do
        let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
        let written ← (fromRecord writer (post.pending placeholder) sealed.1).run previous
        pure ((some written.1, written.2), RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input sealed.1 sealed.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client, StateT.run, simulateQ_bind, bind_apply]
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh decode crypto key input before fresh
  dsimp only [StateT.run] at selected
  rw [selected]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro sealed
  have coins := source_coins (A := Option (RustM RegistrationServerRecordExecutor.Result) × P) crypto key decode
  dsimp only [StateT.run] at coins
  rw [coins]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

/-- A repeated selected nonce remains an explicit component stop before all current writer branches, independently of the fixed decoder. -/
theorem client_repeat (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) (previous : P) (before : SourceState)
    (used : input.nonce ∈ before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run previous)).run before =
      pure ((none, previous), before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client, StateT.run, simulateQ_bind, bind_apply]
  have selected := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat decode crypto key input before used
  dsimp only [StateT.run] at selected
  rw [selected]
  simp only [pure_bind, simulateQ_pure]
  rfl

variable [primitive : AdapterSealPrimitive.Operations]
open RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource (hash platform)

/-- The current actual source AEAD/hash/writer suffix uses the one fixed decoder shared with all later opening routes. -/
theorem client_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure : primitive.Error)
    (decode : RawDecoder) (erased : commitment.CommitmentTranscript)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (placeholder : ratchet.RatchetMaterial)
    (previous : P) (before : SourceState)
    (fresh : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending ∉ before.selected.1.usedNonces)
    (fits : (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.base source pending plaintext).1.length ≤ Usize.max) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
        ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer (Post.ofPending pending) placeholder
          ⟨RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending,
            RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context pending, TranscriptAuthParts.absSlice plaintext⟩).run previous)).run before =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix source failure erased writer pending plaintext).run
          (previous, before.cache) := by
  rw [client_fresh source.crypto _ decode writer _ placeholder _ previous before fresh]
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.sourceSuffix
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.plaintext_ctx source failure hash erased
    (fun request => platform (writer request)) pending plaintext fits]
  rw [StateT.run_bind, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash_program]
  simp only [map_bind, bind_map_left, map_pure]
  apply bind_congr
  intro sealed
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post,
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.fromRecord_platform]
  simp only [platform, StateT.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.client_source
