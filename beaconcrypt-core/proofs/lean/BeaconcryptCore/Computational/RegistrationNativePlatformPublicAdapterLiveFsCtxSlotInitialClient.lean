-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSealing
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord

/-! The actual first-record client joins its literal prefix with fallible allocation, invokes one selected or known CTX seal, then runs the original stateful writer once. Component nonce refusal remains distinct from every Rust error, divergence or ordinary missing writer result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response)

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

/-- The outer optional result denotes component refusal separately from every original source result. -/
abbrev Result (K : Type) := Option (RustM (core.result.Result (Response K) pqxdh.ServerState))

/-- The returned typed CTX record is passed to the original writer with its complete reached platform state. -/
noncomputable def sealing {K P : Type} (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (plaintext : Slice U8) : StateT P (OracleComp Known.Spec) (Result K) := fun previous => do
  let reply ← Material.initialSeal decode value plaintext
  match reply with
  | none => pure (none, previous)
  | some record =>
      simulateQ Known.coin ((fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record).run previous)

/-- Literal prefix allocation retains its actual failure, divergence, refusal and reached platform state. -/
noncomputable def prepare {K P E : Type}
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Known.Spec) (Result K)) :
    StateT P (OracleComp Known.Spec) (Result K) := fun before =>
  match plaintext with
  | .Single bytes => (next bytes).run before
  | .Prefixed header application => do
      let allocated ← simulateQ Known.coin
        (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before)
      match allocated.1 with
      | .fail error => pure (some (.fail error), allocated.2)
      | .div => pure (some .div, allocated.2)
      | .ok none => pure (some (.ok (.Err previous)), allocated.2)
      | .ok (some bytes) => (next bytes).run allocated.2

/-- The actual pending-record client uses its original source context and no native material interpretation. -/
noncomputable def client {K P E : Type} (decode : RawDecoder)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) : StateT P (OracleComp Known.Spec) (Result K) :=
  prepare allocation value.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context)
    (sealing decode writer value)

/-- The single original writer retains every Rust outcome and platform poststate without changing any CTX source field. -/
theorem writer_source {K P : Type} (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (record : CtxRomRecord) (previous : P)
    (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Known.source real decode crypto key)
      (simulateQ Known.coin ((fun result => (some result.1, result.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record).run previous))).run before =
      (fun result => ((some result.1, result.2), before)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record).run previous := by
  rw [Known.coin_program_source]
  simp only [Functor.map_map]

/-- An actual known seal invokes the typed source seal and exactly one original stateful writer, including known aliases. -/
theorem sealing_known {K P : Type} (real : Bool) (targetDecode : RawDecoder) (crypto : Pqxdh.Crypto) (targetKey : CtxKey)
    (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (material : ratchet.RatchetMaterial) (plaintext : Slice U8) (previous : P)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (untouched : Known.Untouched (next, before)) :
    (simulateQ (Known.source real targetDecode crypto targetKey)
      ((sealing decode writer {value with material := .known material} plaintext).run previous)).run (next, before) =
      (do
        let record ← (simulateQ ctxRandomOracle (ctxSeal crypto
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey material)
          ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material,
            RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
            TranscriptAuthParts.absSlice plaintext⟩)).run before.cache
        let written ← (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer
          {value with material := .known material} record.1).run previous
        pure ((some written.1, written.2), (next + 1, Known.afterSeal before next
          ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material,
            RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
            TranscriptAuthParts.absSlice plaintext⟩ record.1 record.2))) := by
  have sealed := Material.known_source real targetDecode crypto targetKey decode material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) next before untouched
  dsimp only [StateT.run] at sealed
  simp only [sealing, Material.initialSeal, StateT.run, simulateQ_bind, bind_apply]
  have sameContext : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context
      {value with material := .known material} =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value := rfl
  rw [sameContext, sealed]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro record
  simpa only [StateT.run, bind_pure_comp] using writer_source real targetDecode crypto targetKey writer
    {value with material := .known material} record.1 previous (next + 1, Known.afterSeal before next
      ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material,
        RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
        TranscriptAuthParts.absSlice plaintext⟩ record.1 record.2)

/-- A fresh selected seal retains its full CTX poststate and runs the actual stateful writer exactly once. -/
theorem sealing_hidden_fresh {K P : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (nonce : CtxNonce) (plaintext : Slice U8) (previous : P)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (fresh : nonce ∉ before.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      ((sealing decode writer {value with material := .hidden nonce} plaintext).run previous)).run (next, before) =
      (do
        let record ← (simulateQ ctxRandomOracle (ctxSeal crypto key
          ⟨nonce, RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
            TranscriptAuthParts.absSlice plaintext⟩)).run before.cache
        let written ← (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer
          {value with material := .hidden nonce} record.1).run previous
        pure ((some written.1, written.2), (next,
          RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before
            ⟨nonce, RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
              TranscriptAuthParts.absSlice plaintext⟩ record.1 record.2))) := by
  have sealed := Material.hidden_fresh decode crypto key nonce
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) next before fresh
  dsimp only [StateT.run] at sealed
  simp only [sealing, Material.initialSeal, StateT.run, simulateQ_bind, bind_apply]
  have sameContext : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context
      {value with material := .hidden nonce} =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value := rfl
  rw [sameContext, sealed]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro record
  simpa only [StateT.run, bind_pure_comp] using writer_source true decode crypto key writer
    {value with material := .hidden nonce} record.1 previous
    (next, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before
      ⟨nonce, RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value,
        TranscriptAuthParts.absSlice plaintext⟩ record.1 record.2)

/-- A repeated selected nonce returns component refusal before the writer, retaining the actual incoming platform and all CTX fields. -/
theorem sealing_hidden_repeat {K P : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (nonce : CtxNonce) (plaintext : Slice U8) (previous : P)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (used : nonce ∈ before.selected.1.usedNonces) :
    (simulateQ (Known.source true decode crypto key)
      ((sealing decode writer {value with material := .hidden nonce} plaintext).run previous)).run (next, before) =
      pure ((none, previous), (next, before)) := by
  have sealed := Material.hidden_repeat decode crypto key nonce
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) next before used
  dsimp only [StateT.run] at sealed
  simp only [sealing, Material.initialSeal, StateT.run, simulateQ_bind, bind_apply]
  have sameContext : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context
      {value with material := .hidden nonce} =
      RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value := rfl
  rw [sameContext, sealed]
  simp only [pure_bind, simulateQ_pure]
  rfl

/-- The private typed source reference keeps the original selected nonce stop, typed real seal and actual writer/P state. -/
noncomputable def sourceSealing {K P : Type} (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (plaintext : Slice U8) (previous : P)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    ProbComp ((Result K × P) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :=
  match value.material with
  | .known material => do
      let input : CtxSealInput := ⟨RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownNonce material,
        RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value, TranscriptAuthParts.absSlice plaintext⟩
      let record ← (simulateQ ctxRandomOracle (ctxSeal crypto
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.knownKey material) input)).run before.cache
      let written ← (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record.1).run previous
      pure ((some written.1, written.2), (next + 1, Known.afterSeal before next input record.1 record.2))
  | .hidden nonce =>
      if nonce ∈ before.selected.1.usedNonces then pure ((none, previous), (next, before)) else do
        let input : CtxSealInput := ⟨nonce,
          RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value, TranscriptAuthParts.absSlice plaintext⟩
        let record ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.cache
        let written ← (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program writer value record.1).run previous
        pure ((some written.1, written.2), (next,
          RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before input record.1 record.2))

/-- Every material constructor derives the complete typed source continuation, without a caller selected-nonce freshness condition. -/
theorem sealing_source {K P : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (plaintext : Slice U8) (previous : P)
    (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) (untouched : Known.Untouched (next, before)) :
    (simulateQ (Known.source true decode crypto key)
      ((sealing decode writer value plaintext).run previous)).run (next, before) =
      sourceSealing crypto key writer value plaintext previous next before := by
  cases material : value.material with
  | known native =>
      have replaced : {value with material := .known native} = value := by
        cases value
        simp_all
      simpa only [replaced, sourceSealing, material] using
        sealing_known true decode crypto key decode writer value native plaintext previous next before untouched
  | hidden nonce =>
      have replaced : {value with material := .hidden nonce} = value := by
        cases value
        simp_all
      by_cases used : nonce ∈ before.selected.1.usedNonces
      · simpa only [replaced, sourceSealing, material, used, ite_true] using
          sealing_hidden_repeat decode crypto key writer value nonce plaintext previous next before used
      · simpa only [replaced, sourceSealing, material, used, ite_false] using
          sealing_hidden_fresh decode crypto key writer value nonce plaintext previous next before used

/-- The private source prefix runs the original allocation once, retaining every reached platform state before the typed source continuation. -/
noncomputable def sourceClient {K P E : Type} (crypto : Pqxdh.Crypto) (key : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (previous : P) (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    ProbComp ((Result K × P) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :=
  match RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context with
  | .Single bytes => sourceSealing crypto key writer value bytes previous next before
  | .Prefixed header application => do
      let allocated ← (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run previous)
      match allocated.1 with
      | .fail error => pure ((some (.fail error), allocated.2), (next, before))
      | .div => pure ((some .div, allocated.2), (next, before))
      | .ok none => pure ((some (.ok (.Err value.state.candidate.previous_state)), allocated.2), (next, before))
      | .ok (some bytes) => sourceSealing crypto key writer value bytes allocated.2 next before

/-- The complete actual allocation/seal/writer program derives its typed source equality and full reached state internally. -/
theorem client_source {K P E : Type} (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (value : Pending K) (previous : P) (next : Nat) (before : AdaptiveCtxDynamicKnownKeys.SourceState)
    (untouched : Known.Untouched (next, before)) :
    (simulateQ (Known.source true decode crypto key) ((client decode allocation writer value).run previous)).run
      (next, before) = sourceClient crypto key allocation writer value previous next before := by
  simp only [client, prepare, sourceClient, StateT.run]
  cases plaintext : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext value.context with
  | Single bytes =>
      exact sealing_source decode crypto key writer value bytes previous next before untouched
  | Prefixed header application =>
      simp only [simulateQ_bind, bind_apply]
      have coins := Known.coin_program_source true decode crypto key
        (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run previous) (next, before)
      dsimp only [StateT.run] at coins
      rw [coins]
      simp only [bind_map_left]
      apply bind_congr
      intro allocated
      rcases allocated with ⟨outcome, afterP⟩
      cases outcome with
      | fail error => rfl
      | div => rfl
      | ok reply => cases reply with
        | none => rfl
        | some bytes => exact sealing_source decode crypto key writer value bytes afterP next before untouched

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.Result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.Result

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.writer_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.writer_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_hidden_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_hidden_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_hidden_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_hidden_repeat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourceSealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourceSealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourceClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourceClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sealing_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client includes [
  BeaconcryptCore.Refinement.AdapterSealJoinBytes.join,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.initialSeal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotRecord.program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.client excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourceClient,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.sourceSealing,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl]
