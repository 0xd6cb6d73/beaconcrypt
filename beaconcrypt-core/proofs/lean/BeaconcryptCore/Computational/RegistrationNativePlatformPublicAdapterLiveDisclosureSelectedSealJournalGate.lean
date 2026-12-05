-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal
/-! The actual writer attempt is retained before its optional formatting and reservation result. The key-free selected seal carries that same private frame journal through the actual dynamic platform continuation. The allocator runs only after successful canonical formatting; a component nonce stop remains a separate outer option. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
open RegistrationNativePlatformOrdinaryGate (gate)
variable {P E : Type}

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl
private theorem pure_apply {S A : Type} {m : Type → Type} [Monad m] (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = (fun result => (function result.1, result.2)) <$> work before :=
  StateT.run_map function work before

private theorem lift_apply {S A : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m A) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

noncomputable def frameLog : QueryImpl RawCtxSourceSeal.SealSpec
    (StateT Frames (OracleComp RawCtxSourceSeal.SealSpec))
  | .inr (.inr frame) => fun past => (fun reply => (reply, past ++ [frame])) <$>
      RawCtxSourceSeal.SealSpec.query (.inr (.inr frame))
  | query => StateT.lift (RawCtxSourceSeal.SealSpec.query query)

noncomputable def source (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceSeal.SealSpec (StateT Frames (StateT (P × CtxRO.QueryCache) ProbComp)) :=
  fun query past => match query with
  | .inr (.inr frame) => (fun reply => (reply, past ++ [frame])) <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve (.inr (.inr frame))
  | query => (fun reply => (reply, past)) <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve query

/-- Every actual source writer request appends its frame before the original optional result; the other leaves retain the exact prior journal. -/
theorem source_query (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RawCtxSourceSeal.SealSpec.Domain) (past : Frames) :
    (source crypto reserve query).run past =
      match query with
      | .inr (.inr frame) => (fun reply => (reply, past ++ [frame])) <$>
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve (.inr (.inr frame))
      | query => (fun reply => (reply, past)) <$>
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve query := by
  rfl

/-- The journaled source is the literal private logging lift of the actual source leaves. -/
theorem source_lift (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve).mapStateTBase frameLog =
      source crypto reserve := by
  funext query past
  change simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source crypto reserve)
    ((frameLog query).run past) = _
  rcases query with input | (bytes | frame)
  all_goals simp only [frameLog, lift_apply, simulateQ_map, simulateQ_spec_query, source, StateT.run]


/-- Complete source sealing keeps its attempted frame even when formatting or reservation refuses; the actual platform continuation and shared cache remain unchanged. -/
theorem source_terminal (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (past : Frames) (previous : P) (cache : CtxRO.QueryCache) :
    ((simulateQ (source crypto reserve) (RawCtxSourceSeal.sealInput input)).run past).run (previous, cache) = (do
      let result ← (simulateQ ctxRandomOracle
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.typed crypto
          CborRawCanonicalBuild.canonicalWriter input)).run cache
      let written ← (gate reserve List.length result.1.1).run previous
      pure ((written.1, past ++ result.1.2), written.2, result.2)) := by
  by_cases width : input.context.associatedData.length = 151
  · simp only [RawCtxSourceSeal.sealInput, source, simulateQ_bind, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.typed,
      _root_.dite_true, StateT.run, map_apply, bind_apply, map_pure, pure_bind,
      crypto.aeadSeal_tag_length, width, ite_true, Functor.map_map]
    simp only [ctxSeal, RawCtxCanonicalSeal.sourceKey, RawCtxCanonicalSeal.sourceNonce,
      RawCtxCanonicalSeal.sourceInput, RawCtxCanonicalSeal.sourceContext, outerInput,
      RawCtxSourceSeal.aeadInput, RawCtxSourceSeal.hashInput, RawCtxSourceSeal.frame,
      BeaconcryptCore.Refinement.RepresentationBridge.absMaterial,
      CtxRomRecord.encode, CtxRomRecord.toRecordCipher, Pqxdh.RecordCipher.encode,
      RawCtxCanonicalSeal.recordFrame, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
      bind_apply, pure_apply, pure_bind, bind_map_left, bind_assoc]
    apply bind_congr
    intro hashed
    simp only [source, map_apply,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source, Functor.map_map]
    rw [RegistrationNativePlatformOrdinaryGate.writer_late]
    simp only [StateT.run, bind_pure_comp]
    rfl
  · simp [RawCtxSourceSeal.sealInput, source, simulateQ_bind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSeal.source,
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.typed,
      width, StateT.run, map_apply, bind_apply, pure_apply, gate]


noncomputable def after (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reply : Option (Option RawCtxSourceSend.Encrypted × Frames)) :
    StateT P ProbComp (Option (Option RawCtxSourceSend.Encrypted × Frames)) :=
  match reply with
  | none => pure none
  | some (ciphertext, frames) =>
      (fun written => some (written, frames)) <$>
        gate reserve (fun value => value.ciphertext.length) ciphertext

noncomputable def sealing (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext) :
    StateT P (OracleComp Spec) (Option (Option RawCtxSourceSend.Encrypted × Frames)) := fun previous => do
  let result ← RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing crypto
    CborRawCanonicalBuild.canonicalWriter pending
  simulateQ PqxdhServerAuthCtxAmbient.coin ((after reserve result).run previous)

/-- Removing only attempted-frame observations gives the identical dynamic selected send callback, including the separate nonce stop and genuine writer refusal. -/
theorem sealing_erase (crypto : Pqxdh.Crypto)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext) :
    (fun reply => reply.map Prod.fst) <$> sealing crypto reserve pending =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing crypto reserve pending := by
  funext previous
  change (((fun reply => reply.map Prod.fst) <$> sealing crypto reserve pending) :
    StateT P (OracleComp Spec) (Option (Option RawCtxSourceSend.Encrypted))).run previous = _
  rw [StateT.run_map]
  simp only [sealing, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.sealing,
    StateT.run, map_bind]
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing_erase]
  simp only [bind_map_left]
  apply bind_congr
  intro result
  cases result with
  | none => simp only [after, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.after,
      pure_apply, simulateQ_pure, map_pure, Option.map_none]
  | some result =>
    rcases result with ⟨ciphertext, frames⟩
    simp only [after, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.after,
      Option.map_some, map_apply, simulateQ_map, Functor.map_map]


/-- Interpreting the real platform continuation retains its exact poststate and the full attempted-frame result, while only the common cache is projected from component history. -/
theorem sealing_run (crypto : Pqxdh.Crypto) (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (previous : P) (before : SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key) ((sealing crypto reserve pending).run previous)).run before = (do
      let result ← (fun result => (result.1, result.2.cache)) <$>
        (simulateQ (sourceImpl true decode crypto key)
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing crypto
            CborRawCanonicalBuild.canonicalWriter pending)).run before
      let written ← (after reserve result.1).run previous
      pure (written.1, written.2, result.2)) := by
  simp only [sealing, StateT.run, simulateQ_bind, bind_apply, map_bind, bind_map_left]
  apply bind_congr
  intro result
  have coins := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins crypto key decode
    ((after reserve result.1).run previous) result.2
  dsimp only [StateT.run] at coins
  rw [coins]
  simp only [Functor.map_map, bind_pure_comp]

/-- Before the explicit selected nonce stop, the key-free canonical callback returns the same source encrypted metadata, attempted frames and shared cache. -/
theorem canonical_source (crypto : Pqxdh.Crypto) (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (before : SourceState)
    (fresh : ∀ nonce, pending.material = .hidden nonce → pending.context.associatedData.length = 151 →
      nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing crypto
          CborRawCanonicalBuild.canonicalWriter pending)).run before =
      (fun result => (some (result.1.1.map (RawCtxSourceSend.encrypted
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input key pending)), result.1.2), result.2)) <$>
        (simulateQ ctxRandomOracle
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.typed crypto
            CborRawCanonicalBuild.canonicalWriter
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input key pending))).run before.cache := by
  have actual := congrArg (fun work => (fun result =>
    (result.1.map (Prod.map (Option.map (RawCtxInterpretedArguments.encrypted
      (RawCtxInterpretedArguments.sealArguments pending))) id), result.2)) <$> work)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.call_source decode crypto key
      CborRawCanonicalBuild.canonicalWriter (RawCtxInterpretedArguments.sealArguments pending) before fresh)
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing,
    simulateQ_map, StateT.run_map, Functor.map_map, Option.map_some,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input,
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.nativeInput,
    RawCtxInterpretedArguments.sealArguments, RawCtxInterpretedArguments.mapInput,
    RawCtxInterpretedArguments.toSealInput, RawCtxInterpretedSend.mapSeal, RawCtxInterpretedSend.nativeSeal,
    RawCtxSourceSend.arguments,
    Prod.map, id_eq] at actual ⊢
  convert actual using 1
  congr 1

/-- The complete key-free seal with dynamic allocation preserves the literal logged source callback, including a failed formatter's attempted frame. No successful writer or whole-source equation is a premise. -/
theorem sealing_source (crypto : Pqxdh.Crypto) (key : PqxdhSecretInputKdf.RootOutput) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxInterpretedSend.Seal RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (previous : P) (before : SourceState)
    (fresh : ∀ nonce, pending.material = .hidden nonce → pending.context.associatedData.length = 151 →
      nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key) ((sealing crypto reserve pending).run previous)).run before =
      (fun result => (some (result.1.1.map (RawCtxSourceSend.encrypted
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input key pending)), result.1.2), result.2)) <$>
        ((simulateQ (source crypto reserve)
          (RawCtxSourceSeal.sealInput
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate.input key pending))).run []).run
          (previous, before.cache) := by
  rw [sealing_run, canonical_source crypto key decode pending before fresh, source_terminal]
  simp only [map_bind, bind_map_left, map_pure, List.nil_append]
  apply bind_congr
  intro result
  simp only [after, StateT.run_map]
  rw [RegistrationNativePlatformOrdinaryGate.gate_map]
  simp only [StateT.run_map, bind_map_left]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.source_terminal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.canonical_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.canonical_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournalGate.sealing_source
