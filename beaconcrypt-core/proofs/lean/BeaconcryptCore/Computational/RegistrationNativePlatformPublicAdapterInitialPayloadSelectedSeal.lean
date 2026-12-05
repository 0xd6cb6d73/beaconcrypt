-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtx
import BeaconcryptCore.Computational.PqxdhServerAuthCtxAmbient
import BeaconcryptCore.Computational.RawCtxSelectedSealConsumer
/-! The current source writer continuation is an executable ordinary selected-key CTX client. Its arguments contain the residual nonce and source post-material fields, while the selected key belongs only to the interpreter. Native failure and component nonce refusal remain separate. The local freshness receipt is explicit; global alias/freshness transport is a separate obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RawCtxSelectedSealConsumer (install)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {P :Type}
private theorem bind_apply {S A B :Type} {m :Type→Type} [Monad m]
    (work :StateT S m A) (next :A→StateT S m B) (before :S) :
    (work >>=next) before=(do let result←work before;next result.1 result.2):=rfl

/-- The selected key has no argument position in the executable request. -/
noncomputable def sealCall (input :CtxSealInput) :OracleComp Spec (Option CtxRomRecord) :=
  Spec.query (.inl (.inl (.inr (.inr input))))

def after (before :SourceState) (input :CtxSealInput) (record :CtxRomRecord) (cache :CtxRO.QueryCache) :SourceState :=
  install before (RawCtxSharedSourceOpening.retain (before.selected,before.cache)
    (RawCtxSelectedMessageSealing.afterSeal (AdaptiveCtxSharedModes.canonicalProjection (before.selected,before.cache)) input record cache))

/-- A first selected nonce invokes the real typed CTX and retains the complete selected/known histories and shared cache. -/
theorem seal_fresh (decode :RawDecoder) (crypto :Pqxdh.Crypto) (key :CtxKey)
    (input :CtxSealInput) (before :SourceState) (fresh :input.nonce∉before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key) (sealCall input)).run before=(do
      let result←(simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
      pure (some result.1,after before input result.1 result.2)) :=by
  change (simulateQ (sourceImpl true decode crypto key)
    (simulateQ RawCtxSelectedSealConsumer.liftSelected
      (ReceiveSpec.query (.inl (.inr (.inr input)))))).run before=_
  rw [RawCtxSelectedSealConsumer.lifted_complete,RawCtxSelectedSealConsumer.canonical_complete]
  simp only [simulateQ_spec_query,Functor.map_map]
  change (fun result=>(result.1,install before (RawCtxSharedSourceOpening.retain (before.selected,before.cache) result.2))) <$>
    AdaptiveCtxCanonical.canonicalCtx crypto key (.inr input)
      (AdaptiveCtxSharedModes.canonicalProjection (before.selected,before.cache))=_
  rw [RawCtxSelectedMessageSealing.canonical_fresh crypto key input _ fresh]
  simp only [map_bind,map_pure,after,AdaptiveCtxSharedModes.canonicalProjection,AdaptiveCtxSharedHash.install]

/-- A used selected nonce is an explicit component stop; it does not invoke a source writer or invent native None. -/
theorem seal_repeat (decode :RawDecoder) (crypto :Pqxdh.Crypto) (key :CtxKey)
    (input :CtxSealInput) (before :SourceState) (used :input.nonce∈before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true decode crypto key) (sealCall input)).run before=pure (none,before) :=by
  change (simulateQ (sourceImpl true decode crypto key)
    (simulateQ RawCtxSelectedSealConsumer.liftSelected
      (ReceiveSpec.query (.inl (.inr (.inr input)))))).run before=_
  rw [RawCtxSelectedSealConsumer.lifted_complete,RawCtxSelectedSealConsumer.canonical_complete]
  simp only [simulateQ_spec_query,Functor.map_map]
  change (fun result=>(result.1,install before (RawCtxSharedSourceOpening.retain (before.selected,before.cache) result.2))) <$>
    AdaptiveCtxCanonical.canonicalCtx crypto key (.inr input)
      (AdaptiveCtxSharedModes.canonicalProjection (before.selected,before.cache))=_
  simp only [AdaptiveCtxCanonical.canonicalCtx,ctxAdversaryImpl,QueryImpl.add_apply_inr,
    ctxSealOracle,StateT.run,AdaptiveCtxCanonical.sealPrivateInputs,AdaptiveCtxSharedModes.canonicalProjection,
    AdaptiveCtxSharedHash.install,used,ite_true,pure_bind,map_pure]
  rfl

/-- The exact current fallible writer runs after the selected oracle replies; the outer option distinguishes nonce-stop from every source result. -/
noncomputable def client
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post :Post) (placeholder :ratchet.RatchetMaterial) (input :CtxSealInput) :
    StateT P (OracleComp Spec) (Option (RustM RegistrationServerRecordExecutor.Result)) :=fun previous=>do
  let reply ← sealCall input
  match reply with
  | none => pure (none, previous)
  | some sealed =>
    simulateQ PqxdhServerAuthCtxAmbient.coin
      ((fun result => (some result.1, result.2)) <$>
        (fromRecord writer (post.pending placeholder) sealed).run previous)

/-- All probabilistic source writer work is forwarded literally, preserving every component field. -/
theorem source_coins {A :Type} (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key :CtxKey) (read :RawCtxReceive.FrameDecoder) (work :ProbComp A) (before :SourceState) :
    (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
      (simulateQ PqxdhServerAuthCtxAmbient.coin work)).run before=(fun value=>(value,before)) <$>work :=by
  have exactSource:=congrArg (Functor.map (fun result=> (result.1,result.2.2)))
    (PqxdhServerAuthCtxAmbient.coin_program source key read work ((),before))
  simpa only [RawCtxSelectedReceiveCompiler.evaluated,StateT.run,Functor.map_map,Prod.mk.eta,id_map'] using exactSource

/-- After a fresh selected seal, the complete actual stateful source writer runs once and its exact Rust result/P state survives. -/
theorem client_fresh (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (key :CtxKey)
    (read :RawCtxReceive.FrameDecoder)
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post :Post) (placeholder :ratchet.RatchetMaterial) (input :CtxSealInput) (previous :P) (before :SourceState)
    (fresh :input.nonce∉before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
      ((client writer post placeholder input).run previous)).run before=(do
      let sealed←(simulateQ ctxRandomOracle (ctxSeal source.crypto key input)).run before.cache
      let written←(fromRecord writer (post.pending placeholder) sealed.1).run previous
      pure ((some written.1,written.2),after before input sealed.1 sealed.2)) :=by
  simp only [client,StateT.run,simulateQ_bind,bind_apply]
  have selected:=seal_fresh (RawCtxUniversalDecoder.decoder read) source.crypto key input before fresh
  dsimp only [StateT.run] at selected
  rw [selected]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro sealed
  have coins:=source_coins (A:=Option (RustM RegistrationServerRecordExecutor.Result)×P) source key read
  dsimp only [StateT.run] at coins
  rw [coins]
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply]

/-- Reused-nonce stop occurs before every source writer branch and retains the complete protocol/platform/component state. -/
theorem client_repeat (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (key :CtxKey)
    (read :RawCtxReceive.FrameDecoder)
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post :Post) (placeholder :ratchet.RatchetMaterial) (input :CtxSealInput) (previous :P) (before :SourceState)
    (used :input.nonce∈before.selected.1.usedNonces) :
    (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder read) source.crypto key)
      ((client writer post placeholder input).run previous)).run before=pure ((none,previous),before) :=by
  simp only [client,StateT.run,simulateQ_bind,bind_apply]
  have selected:=seal_repeat (RawCtxUniversalDecoder.decoder read) source.crypto key input before used
  dsimp only [StateT.run] at selected
  rw [selected]
  simp only [pure_bind,simulateQ_pure]
  rfl

/-- The actual stateful writer adds no selected seal calls; the complete source callback bills its one attempted selected seal. -/
theorem client_seal_bound
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post :Post) (placeholder :ratchet.RatchetMaterial) (input :CtxSealInput) (previous :P) :
    ((client writer post placeholder input).run previous).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) 1:=by
  unfold client sealCall
  change ((Spec.query (.inl (.inl (.inr (.inr input)))) >>= _) :OracleComp Spec (Option (RustM RegistrationServerRecordExecutor.Result)×P)).IsQueryBoundP _ _
  rw [isQueryBoundP_query_bind_iff]
  constructor
  · simp [AdaptiveCtxDynamicKnownBounds.TargetClass,AdaptiveCtxQueryBounds.SourceSeal]
  · intro reply
    cases reply with
    | none=>simp
    | some sealed=>
      exact (PqxdhServerAuthCtxAmbient.coin_other
        ((fun result=>(some result.1,result.2)) <$>(fromRecord writer (post.pending placeholder) sealed).run previous)).2.1

/-- No source writer branch opens a selected ciphertext; this bill also covers nonce stop and every native failure. -/
theorem client_raw_bound
    (writer :record_effects.RecordWriteRequest→StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post :Post) (placeholder :ratchet.RatchetMaterial) (input :CtxSealInput) (previous :P) :
    ((client writer post placeholder input).run previous).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) 0:=by
  unfold client sealCall
  change ((Spec.query (.inl (.inl (.inr (.inr input)))) >>= _) :OracleComp Spec (Option (RustM RegistrationServerRecordExecutor.Result)×P)).IsQueryBoundP _ _
  rw [isQueryBoundP_query_bind_iff]
  constructor
  · simp [AdaptiveCtxDynamicKnownBounds.TargetClass,AdaptiveCtxReceive.IsRawQuery]
  · intro reply
    cases reply with
    | none=>simp
    | some sealed=>
      exact (PqxdhServerAuthCtxAmbient.coin_other
        ((fun result=>(some result.1,result.2)) <$>(fromRecord writer (post.pending placeholder) sealed).run previous)).2.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.source_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.source_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_raw_bound
