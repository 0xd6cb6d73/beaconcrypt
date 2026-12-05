-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCheckedRecordJournal
/-! Charged source-only sealing instrumentation. The actual source AEAD/hash updates both the original World charge and the complete operational journal before the original native writer. Every external source coin runs through its original charged World effect. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View ctx realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (external publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {n : Nat} {P A : Type}

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

noncomputable def externalSource (work : StateT P ProbComp A) : StateT (P × State n) ProbComp A := fun before =>
  (fun result => (result.1, (result.2.1, (result.2.2.1, { before.2.2 with cache := result.2.2.2 })))) <$>
    (evaluate realEffects (RegistrationNativePlatformEffectCompiler.compile work)).run (publicProject before)

/-- The concrete native source probability program keeps the full operational journal beside its original World and platform effects. -/
theorem external_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT P ProbComp A) (before : P × State n) :
    (evaluate (ctx decode crypto key) (external work)).run before =
      (externalSource work).run before :=
  RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.external_full decode crypto key work before

noncomputable def sealing (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) :
    StateT (State n) ProbComp (Option CtxRomRecord) := fun before =>
  if input.nonce ∈ before.2.selected.1.usedNonces then pure (none, before)
  else do
    let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.2.cache
    pure (some sealed.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.charge .hash before.1,
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before.2 input sealed.1 sealed.2))

/-- Both nonce branches of the actual selected seal retain the full source journal and its actual hash charge; repeated nonce refusal has no native effect. -/
theorem seal_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : State n) :
    (simulateQ (ctx decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)).run before =
      (sealing crypto key input).run before := by
  by_cases used : input.nonce ∈ before.2.selected.1.usedNonces
  · have actual := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_repeat decode crypto key input before.2 used
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query, StateT.run] at actual
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query,
      ctx, StateT.run, actual, map_pure, sealing, ite_eq_left used,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
      Option.isSome_none, Bool.false_eq_true, ite_false]
  · have actual := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.seal_fresh decode crypto key input before.2 used
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query, StateT.run] at actual
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall, simulateQ_spec_query,
      ctx, StateT.run, actual, Functor.map_map, sealing, ite_eq_right used,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
      Option.isSome_some, ite_true, bind_pure_comp]


noncomputable def liftedSeal (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) :
    StateT (P × State n) ProbComp (Option CtxRomRecord) := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> (sealing crypto key input).run before.2

noncomputable def suffix (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (input : CtxSealInput) :
    StateT (P × State n) ProbComp (Option (RustM RegistrationServerRecordExecutor.Result)) := do
  let reply ← liftedSeal crypto key input
  match reply with
  | none => pure none
  | some sealed => some <$> externalSource (fromRecord writer pending sealed)

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The original platform coordinate survives the literal selected sealing call, including its separate nonce stop. -/
theorem lifted_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (input : CtxSealInput) (before : P × State n) :
    (evaluate (ctx decode crypto key)
      (StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input))).run before =
      (liftedSeal crypto key input).run before := by
  have actual := congrArg (Functor.map (fun result => (result.1, (before.1, result.2))))
    (seal_source decode crypto key input before.2)
  simpa only [evaluate, lift_apply, liftedSeal, simulateQ_map, map_apply, StateT.run, Functor.map_map, Prod.map, id_eq] using actual

private theorem client_body
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) :
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input =
      (do let reply ← StateT.lift (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall input)
          match reply with
          | none => pure none
          | some sealed => some <$> external (fromRecord writer (post.pending placeholder) sealed)) := by
  funext before
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client,
    StateT.run, StateT.monad_bind_def, StateT.bind, lift_apply, bind_map_left]
  apply bind_congr
  intro reply
  cases reply with
  | none => rfl
  | some sealed => simp only [external, map_apply, simulateQ_map]; rfl

/-- The complete actual selected seal/writer keeps its full operational history and actual World charges on both used and unused nonces, without a freshness premise. -/
theorem client_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput)
    (before : P × State n) :
    (evaluate (ctx decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input)).run before =
      (suffix crypto key writer (post.pending placeholder) input).run before := by
  rw [client_body]
  unfold suffix
  rw [(evaluate_hom _).map_bind]
  simp only [StateT.run_bind]
  rw [lifted_source]
  apply bind_congr
  intro result
  cases result.1 with
  | none => simp only [(evaluate_hom _).map_pure, StateT.run_pure]
  | some sealed =>
    simp only [(evaluate_hom _).map_map, StateT.run_map]
    rw [external_source]

/-- At the literal reached source pending object, the writer continuation is the actual current source continuation, independently of the client's placeholder key. -/
theorem pending_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (placeholder : ratchet.RatchetMaterial)
    (before : P × State n) :
    (evaluate (ctx decode source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending))
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer (Post.ofPending pending) placeholder
        (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext))).run before =
      (suffix source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) writer pending
        (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext)).run before := by
  rw [client_source]
  unfold suffix
  congr 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.external_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.external_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.seal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.lifted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.lifted_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.pending_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.pending_source
