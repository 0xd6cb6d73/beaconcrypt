-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealGate
import BeaconcryptCore.Computational.PqxdhDeploymentNative
/-! The selected ordinary seal retains every frame handed to the literal writer, including a later formatter refusal. The journal is private and contains the same sequence/sender/ciphertext frame; no selected key or hash cache is an argument of the executable. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RawCtxSelectedMessageKey (Slot)
abbrev Frames := List RawCtxReceive.DecodedFrame
abbrev Result := Option (Option Pqxdh.Bytes × Frames)

def typed (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxSourceSend.SealInput) : OracleComp CtxRO (Option Pqxdh.Bytes × Frames) :=
  if width : input.context.associatedData.length = 151 then do
    let record ← ctxSeal crypto (RawCtxCanonicalSeal.sourceKey input) (RawCtxCanonicalSeal.sourceInput input width)
    let frame := RawCtxCanonicalSeal.recordFrame input record
    pure (writer frame, [frame])
  else pure (none, [])

noncomputable def known (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxSourceSend.SealInput) : OracleComp ReceiveSpec (Option Pqxdh.Bytes × Frames) :=
  simulateQ AdaptiveCtxSharedTarget.forward (simulateQ RawCtxSelectedMessageSealing.hashLift (typed crypto writer input))

private theorem pure_apply {T A : Type} {m : Type → Type} [Monad m] (value : A) (before : T) :
    (pure value : StateT T m A) before = pure (value, before) := rfl
private theorem bind_apply {T A B : Type} {m : Type → Type} [Monad m]
    (work : StateT T m A) (next : A → StateT T m B) (before : T) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

noncomputable def rom (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer) :
    QueryImpl RawCtxSourceSeal.SealSpec (StateT Frames (OracleComp CtxRO))
  | .inl input => pure (some (crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext))
  | .inr (.inl bytes) => fun past => (fun digest => (some digest.toList, past)) <$> CtxRO.query ((), bytes)
  | .inr (.inr frame) => fun past => pure (writer frame, past ++ [frame])

/-- The journal observes the actual source seal program's writer request before optional formatting refusal, retaining the exact full frame and every earlier observation. -/
theorem source_typed (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxSourceSend.SealInput) (past : Frames) :
    (simulateQ (rom crypto writer) (RawCtxSourceSeal.sealInput input)).run past =
      (fun result => (result.1, past ++ result.2)) <$> typed crypto writer input := by
  by_cases width : input.context.associatedData.length = 151
  · simp [RawCtxSourceSeal.sealInput, rom, typed, width, simulateQ_bind,
      StateT.run, bind_apply, pure_apply, crypto.aeadSeal_tag_length,
      ctxSeal, RawCtxCanonicalSeal.sourceKey, RawCtxCanonicalSeal.sourceNonce,
      RawCtxCanonicalSeal.sourceInput, RawCtxCanonicalSeal.sourceContext, outerInput,
      RawCtxSourceSeal.hashInput, RawCtxSourceSeal.aeadInput, RepresentationBridge.absMaterial,
      RawCtxCanonicalSeal.recordFrame, CtxRomRecord.encode,
      CtxRomRecord.toRecordCipher, Pqxdh.RecordCipher.encode, RawCtxSourceSeal.frame]
  · simp [RawCtxSourceSeal.sealInput, rom, typed, width, StateT.run, bind_apply, pure_apply]

noncomputable def selected (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : U64)
    (context : RawCtxSourceSend.SealContext) : OracleComp ReceiveSpec Result :=
  if width : context.associatedData.length = 151 then do
    let reply ← ReceiveSpec.query (.inl (.inr (.inr (RawCtxSelectedMessageSealing.selectedInput nonce sequence context width))))
    pure (match reply with
      | none => none
      | some record =>
        let frame : RawCtxReceive.DecodedFrame := ⟨sequence, context.senderId, record.encode⟩
        some (writer frame, [frame]))
  else pure (some (none, []))

def forget : Result → RawCtxSelectedMessageSealing.SealResult
  | none => .repeatedNonce
  | some result => .completed result.1

/-- Removing the private frame journal leaves the identical known-material seal, including the original formatter refusal. -/
theorem typed_erase (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer) (input : RawCtxSourceSend.SealInput) :
    Prod.fst <$> typed crypto writer input = RawCtxCanonicalSeal.typedSource crypto writer input := by
  unfold typed RawCtxCanonicalSeal.typedSource
  split <;> simp only [map_bind, map_pure]

/-- Known-key hash requests and source control are unchanged when the attempted-frame observation is erased. -/
theorem known_erase (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer) (input : RawCtxSourceSend.SealInput) :
    Prod.fst <$> known crypto writer input = RawCtxSelectedMessageSealing.known crypto writer input := by
  have actual := congrArg (fun work => simulateQ AdaptiveCtxSharedTarget.forward
    (simulateQ RawCtxSelectedMessageSealing.hashLift work)) (typed_erase crypto writer input)
  simpa only [simulateQ_map, known, RawCtxSelectedMessageSealing.known] using actual

/-- The same selected request and nonce-stop branch remain after erasing its private writer-frame journal. -/
theorem selected_erase (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : U64)
    (context : RawCtxSourceSend.SealContext) :
    forget <$> selected writer nonce sequence context = RawCtxSelectedMessageSealing.selected writer nonce sequence context := by
  unfold selected RawCtxSelectedMessageSealing.selected
  split
  · simp only [map_bind]
    apply bind_congr
    intro reply
    cases reply <;> rfl
  · rfl

noncomputable def call (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) : OracleComp Spec Result :=
  simulateQ RawCtxSelectedSealConsumer.liftSelected (match input.material with
    | .hidden nonce => selected writer nonce input.sequence input.context
    | .known material => some <$> known crypto writer ⟨material, input.sequence, input.context⟩)

/-- The full selected/known callback retains the exact original oracle tree after erasing only its attempted-frame journal. -/
theorem call_erase (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    forget <$> call crypto writer input = RawCtxSelectedSealConsumer.call crypto writer input := by
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | hidden nonce =>
    have actual := congrArg (simulateQ RawCtxSelectedSealConsumer.liftSelected) (selected_erase writer nonce sequence context)
    simpa only [simulateQ_map, call, RawCtxSelectedSealConsumer.call] using actual
  | known material =>
    have actual := congrArg (fun work => RawCtxSelectedMessageSealing.SealResult.completed <$>
      simulateQ RawCtxSelectedSealConsumer.liftSelected work) (known_erase crypto writer ⟨material, sequence, context⟩)
    simpa only [call, RawCtxSelectedSealConsumer.call, simulateQ_map, Functor.map_map, forget] using actual

noncomputable def sealing (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) :
    OracleComp Spec (Option (Option RawCtxSourceSend.Encrypted × Frames)) :=
  (fun result => result.map (Prod.map (Option.map (RawCtxInterpretedArguments.encrypted
      (RawCtxInterpretedArguments.sealArguments pending))) id)) <$>
    call crypto writer (RawCtxInterpretedArguments.sealArguments pending)

/-- The ordinary encrypted reply and every oracle choice remain exactly the earlier selected seal when only its private frame journal is removed. -/
theorem sealing_erase (crypto : Pqxdh.Crypto) (writer : RawCtxMixedShared.Writer)
    (pending : RawCtxInterpretedSend.Seal Slot RawCtxSourceSend.SealContext) :
    (fun result => result.map Prod.fst) <$> sealing crypto writer pending =
      RawCtxSelectedSealConsumer.sealing crypto writer pending := by
  have actual := congrArg (Functor.map (RawCtxSelectedSealConsumer.reply (RawCtxInterpretedArguments.sealArguments pending)))
    (call_erase crypto writer (RawCtxInterpretedArguments.sealArguments pending))
  simp only [sealing, RawCtxSelectedSealConsumer.sealing, Functor.map_map] at actual ⊢
  refine Eq.trans ?_ actual
  congr 1
  funext result
  cases result <;> rfl

/-- Known material uses exactly the shared source cache and its actual attempted-frame journal, including known/selected byte aliases and writer refusal. -/
theorem known_source (real : Bool) (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (input : RawCtxSourceSend.SealInput) (before : SourceState) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (sourceImpl real decode crypto key)
        (simulateQ RawCtxSelectedSealConsumer.liftSelected (known crypto writer input))).run before =
      (simulateQ ctxRandomOracle (typed crypto writer input)).run before.cache := by
  rw [RawCtxSelectedSealConsumer.lifted_cache]
  unfold known
  rw [AdaptiveCtxSharedModes.forward_complete]
  simp only [Functor.map_map, Prod.map_def, AdaptiveCtxSharedModes.replaceShared, id_eq]
  have actual := AdaptiveCtxSharedTarget.cache_schedule
    (simulateQ RawCtxSelectedMessageSealing.hashLift (typed crypto writer input))
      (before.cache, before.selected.1.publicInputs)
  rw [RawCtxSelectedMessageSealing.hash_interpretation] at actual
  exact actual

/-- A fresh selected nonce performs the same inner source seal and logs its full attempted writer frame even when that writer returns None. -/
theorem canonical_selected (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : U64)
    (context : RawCtxSourceSend.SealContext) (width : context.associatedData.length = 151)
    (before : AdaptiveCtxCanonical.CanonicalState) (fresh : nonce ∉ before.ctx.usedNonces) :
    (simulateQ (AdaptiveCtxCanonical.canonicalImpl decode crypto key) (selected writer nonce sequence context)).run before = (do
      let result ← (simulateQ ctxRandomOracle (ctxSeal crypto key
        (RawCtxSelectedMessageSealing.selectedInput nonce sequence context width))).run before.ctx.cache
      let frame : RawCtxReceive.DecodedFrame := ⟨sequence, context.senderId, result.1.encode⟩
      pure (some (writer frame, [frame]),
        RawCtxSelectedMessageSealing.afterSeal before (RawCtxSelectedMessageSealing.selectedInput nonce sequence context width) result.1 result.2)) := by
  simp only [selected, dite_eq_left width, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  change (do
    let result ← AdaptiveCtxCanonical.canonicalCtx crypto key
      (.inr (RawCtxSelectedMessageSealing.selectedInput nonce sequence context width)) before
    pure ((match result.1 with
      | none => none
      | some record => some (writer (⟨sequence, context.senderId, record.encode⟩ : RawCtxReceive.DecodedFrame),
        [(⟨sequence, context.senderId, record.encode⟩ : RawCtxReceive.DecodedFrame)])), result.2)) = _
  rw [RawCtxSelectedMessageSealing.canonical_fresh crypto key
    (RawCtxSelectedMessageSealing.selectedInput nonce sequence context width) before fresh]
  simp only [bind_assoc, pure_bind]

/-- Projection of the same selected canonical execution retains the literal source attempted-frame journal and complete shared cache. -/
theorem canonical_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : U64)
    (context : RawCtxSourceSend.SealContext) (width : context.associatedData.length = 151)
    (before : AdaptiveCtxCanonical.CanonicalState) (fresh : nonce ∉ before.ctx.usedNonces) :
    (fun result => (result.1, result.2.ctx.cache)) <$>
      (simulateQ (AdaptiveCtxCanonical.canonicalImpl decode crypto key) (selected writer nonce sequence context)).run before =
      (fun result => (some result.1, result.2)) <$>
        (simulateQ ctxRandomOracle (typed crypto writer
          (RawCtxSelectedMessageSealing.selectedNative key nonce sequence context))).run before.ctx.cache := by
  rw [canonical_selected decode crypto key writer nonce sequence context width before fresh]
  have fields := RawCtxSelectedMessageSealing.selected_input key nonce sequence context width
  have width' : (RawCtxSelectedMessageSealing.selectedNative key nonce sequence context).context.associatedData.length = 151 := width
  unfold typed
  rw [dite_eq_left width', fields.1, fields.2]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
    RawCtxSelectedMessageSealing.afterSeal, CtxHandlerState.addSeal, RawCtxCanonicalSeal.recordFrame,
    RawCtxSelectedMessageSealing.selectedNative]

/-- The actual selected component retains all other histories while its full journal/ciphertext value has exactly the native source cache marginal. -/
theorem selected_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer) (nonce : NonceOutput) (sequence : U64)
    (context : RawCtxSourceSend.SealContext) (width : context.associatedData.length = 151)
    (before : SourceState) (fresh : nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key)
        (simulateQ RawCtxSelectedSealConsumer.liftSelected (selected writer nonce sequence context))).run before =
      (fun result => (some result.1, result.2)) <$>
        (simulateQ ctxRandomOracle (typed crypto writer
          (RawCtxSelectedMessageSealing.selectedNative key nonce sequence context))).run before.cache := by
  rw [RawCtxSelectedSealConsumer.lifted_cache, RawCtxSelectedSealConsumer.canonical_complete]
  simpa only [Functor.map_map, RawCtxSharedSourceOpening.retain, AdaptiveCtxSharedHash.separate,
    AdaptiveCtxSharedModes.canonicalProjection, AdaptiveCtxSharedHash.install] using
      canonical_source decode crypto key writer nonce sequence context width
        (AdaptiveCtxSharedModes.canonicalProjection (before.selected, before.cache)) fresh

noncomputable def nativeInput (key : RootOutput)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) : RawCtxSourceSend.SealInput :=
  RawCtxInterpretedArguments.toSealInput (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input)

/-- Before the separately accounted selected-nonce stop, every known/selected opaque callback has the original complete source writer journal and cache, including all formatting refusals. -/
theorem call_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : RootOutput)
    (writer : RawCtxMixedShared.Writer)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) (before : SourceState)
    (fresh : ∀ nonce, input.material = .hidden nonce → input.context.associatedData.length = 151 →
      nonce ∉ before.selected.1.usedNonces) :
    (fun result => (result.1, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key) (call crypto writer input)).run before =
      (fun result => (some result.1, result.2)) <$>
        (simulateQ ctxRandomOracle (typed crypto writer (nativeInput key input))).run before.cache := by
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | known material =>
    have actual := congrArg (Functor.map (fun result => (some result.1, result.2)))
      (known_source true decode crypto key writer ⟨material, sequence, context⟩ before)
    simpa only [call, nativeInput, RawCtxInterpretedArguments.toSealInput, RawCtxInterpretedArguments.mapInput,
      RawCtxSelectedMessageKey.interpret, simulateQ_map, StateT.run_map, Functor.map_map] using actual
  | hidden nonce =>
    by_cases width : context.associatedData.length = 151
    · exact selected_source decode crypto key writer nonce sequence context width before (fresh nonce rfl width)
    · simp only [call, selected, width, _root_.dite_false, simulateQ_pure, StateT.run_pure, map_pure,
        typed, nativeInput, RawCtxInterpretedArguments.toSealInput, RawCtxInterpretedArguments.mapInput]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.typed_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.typed_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.known_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.known_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.selected_erase' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.selected_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.call_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.call_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.source_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.source_typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.sealing_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.canonical_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.canonical_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.canonical_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.canonical_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.call_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal.call_source
