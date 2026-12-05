-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal
/-! Unfiltered literal native sealing with full operational history and original World charge. The source always executes the real AEAD/hash/writer; nonce reuse is an actual source event, separate from the compiler's explicit stop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View project realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (publicProject)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal (externalSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {n : Nat} {P A : Type}

noncomputable def sealing (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) :
    StateT (State n) ProbComp CtxRomRecord := fun before => do
  let sealed ← (simulateQ ctxRandomOracle (ctxSeal crypto key input)).run before.2.cache
  pure (sealed.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.charge .hash before.1,
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before.2 input sealed.1 sealed.2))

/-- Unfiltered source sealing has exactly the literal native functional AEAD/commitment and original World hash charge at every nonce; erasing its journal requires no freshness premise. -/
theorem sealing_source (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) (before : State n) :
    (fun result => (some result.1, project result.2)) <$> (sealing crypto key input).run before =
      (simulateQ realEffects (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.localSeal crypto key input)).run (project before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.local_seal]
  simp only [sealing, StateT.run, project, bind_pure_comp, Functor.map_map,
    RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_cache]

/-- An actual repeated source seal retains its duplicate nonce receipt even though the checked component would stop before sealing. -/
theorem repeated (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) (before : State n)
    (used : input.nonce ∈ before.2.selected.1.usedNonces) (result : CtxRomRecord × State n)
    (supported : result ∈ support ((sealing crypto key input).run before)) :
    ¬ result.2.2.selected.1.usedNonces.Nodup := by
  simp only [sealing, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨sealed, _called, produced⟩ := supported
  simp only [mem_support_pure_iff] at produced
  cases produced
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.after_nonce]
  intro unique
  exact (List.nodup_cons.mp unique).1 used

noncomputable def liftedSeal (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) :
    StateT (P × State n) ProbComp CtxRomRecord := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> (sealing crypto key input).run before.2

noncomputable def suffix (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) :
    StateT (P × State n) ProbComp (RustM RegistrationServerRecordExecutor.Result) := do
  let sealed ← liftedSeal source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
    (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext)
  externalSource (fromRecord writer pending sealed)


private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- The original source platform coordinate is preserved beside the unfiltered native seal and original charged World/cache, without a freshness premise. -/
theorem lifted_source (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) (before : P × State n) :
    (fun result => (some result.1, publicProject result.2)) <$> (liftedSeal crypto key input).run before =
      (evaluate realEffects (StateT.lift
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger.localSeal crypto key input))).run (publicProject before) := by
  have actual := congrArg (Functor.map (fun result => (result.1, (before.1, result.2))))
    (sealing_source crypto key input before.2)
  simpa only [evaluate, lift_apply, liftedSeal, simulateQ_map, map_apply, StateT.run,
    Functor.map_map, Prod.map, id_eq, publicProject] using actual

/-- Original native probability work preserves its exact projected World/platform/cache while retaining the operational source journal. -/
theorem external_project (work : StateT P ProbComp A) (before : P × State n) :
    Prod.map id publicProject <$> (externalSource work).run before =
      (evaluate realEffects (RegistrationNativePlatformEffectCompiler.compile work)).run (publicProject before) := by
  simp only [externalSource, StateT.run, Functor.map_map, Prod.map, id_eq, publicProject, project]
  exact id_map _

/-- The entire unfiltered source suffix is the literal native functional seal, commitment and original stateful writer on the same World/cache, including writer failure/divergence and repeated nonces. -/
theorem suffix_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (placeholder : ratchet.RatchetMaterial)
    (before : P × State n) :
    (fun result => (some result.1, publicProject result.2)) <$> (suffix source writer pending plaintext).run before =
      (evaluate realEffects (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient source.crypto
        (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) writer (Post.ofPending pending) placeholder
        (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext))).run (publicProject before) := by
  unfold suffix RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient
  rw [(evaluate_hom _).map_bind]
  simp only [StateT.run_bind, map_bind]
  rw [← lifted_source]
  simp only [bind_map_left]
  apply bind_congr
  intro result
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord_post]
  have actual := congrArg (Functor.map (fun value => (some value.1, value.2)))
    (external_project (fromRecord writer pending result.1) result.2)
  simpa only [(evaluate_hom _).map_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] using actual


/-- The checked and unfiltered source seals differ exactly by the explicit pre-seal nonce stop; the unfiltered branch still has the literal native AEAD/hash semantics. -/
theorem sealing_checked (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) (before : State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.sealing crypto key input).run before =
      if input.nonce ∈ before.2.selected.1.usedNonces then pure (none, before)
      else Prod.map some id <$> (sealing crypto key input).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.sealing sealing
  dsimp only [StateT.run]
  split_ifs <;> simp only [map_bind, map_pure, Prod.map, id_eq]

private theorem lifted_checked (crypto : Pqxdh.Crypto) (key : CtxKey) (input : CtxSealInput) (before : P × State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.liftedSeal crypto key input).run before =
      if input.nonce ∈ before.2.2.selected.1.usedNonces then pure (none, before)
      else Prod.map some id <$> (liftedSeal crypto key input).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.liftedSeal liftedSeal
  have checked := sealing_checked crypto key input before.2
  dsimp only [StateT.run] at checked ⊢
  rw [checked]
  split_ifs <;> simp only [map_pure, Functor.map_map, Prod.map, id_eq]

/-- At the actual reached plaintext boundary, the entire checked source suffix is exactly the unfiltered native suffix except for its separate repeated-nonce stop. -/
theorem suffix_checked (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (before : P × State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.suffix source.crypto
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending) writer pending
      (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext)).run before =
      if RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending ∈ before.2.2.selected.1.usedNonces then pure (none, before)
      else (fun result => (some result.1, result.2)) <$> (suffix source writer pending plaintext).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageSealJournal.suffix suffix
  simp only [StateT.run_bind, map_bind]
  rw [lifted_checked]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input]
  split_ifs <;> simp only [pure_bind, StateT.run_pure, bind_map_left, StateT.run_map, Prod.map, id_eq]

private theorem external_nonce (work : StateT P ProbComp A) (before : P × State n) (result : A × (P × State n))
    (supported : result ∈ support ((externalSource work).run before)) :
    result.2.2.2.selected.1.usedNonces = before.2.2.selected.1.usedNonces := by
  simp only [externalSource, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

/-- A genuine repeated native seal keeps its duplicate receipt through every original writer result, including Rust failure and divergence. -/
theorem suffix_repeated (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (pending : registration.ServerRecordAead) (plaintext : Slice U8) (before : P × State n)
    (used : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.nonce pending ∈ before.2.2.selected.1.usedNonces)
    (result : RustM RegistrationServerRecordExecutor.Result × (P × State n))
    (supported : result ∈ support ((suffix source writer pending plaintext).run before)) :
    ¬ result.2.2.2.selected.1.usedNonces.Nodup := by
  simp only [suffix, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨sealed, first, written⟩ := supported
  have kept := external_nonce (fromRecord writer pending sealed.1) sealed.2 result written
  simp only [liftedSeal, StateT.run, support_map] at first
  obtain ⟨actual, called, produced⟩ := first
  cases produced
  rw [kept]
  exact repeated source.crypto (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.key pending)
    (RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal.input pending plaintext) before.2 used actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.sealing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.sealing_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.lifted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.lifted_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.external_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.external_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.sealing_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.sealing_checked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_checked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredSealJournal.suffix_repeated
