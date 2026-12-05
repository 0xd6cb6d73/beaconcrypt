-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal
/-! Source-only full operational opening history for the corrected current initial Finish. The actual source key is confined to this interpreter, all malformed/modified/replay branches retain their native result, and reached failures keep their private opening receipt. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationBeaconBoundSource (PublicAgreement frame)
variable {Auxiliary : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

/-- Every reached real typed opening records its attempt, including failed commitment or AEAD verification. -/
theorem after_raw (before : SourceState) (target : CtxUnclaimedAcceptance.Target) (cache : CtxRO.QueryCache) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.after before target cache).selected.1.rawAttempts =
      before.selected.1.rawAttempts + 1 := rfl

/-- Opening retains all prior nonce/seal/public/replay and known histories while adding exactly its actual private commitment suffix. -/
theorem after_histories (before : SourceState) (target : CtxUnclaimedAcceptance.Target) (cache : CtxRO.QueryCache) :
    let after := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.after before target cache
    after.selected.1 = { before.selected.1 with
      rawAttempts := before.selected.1.rawAttempts + 1
      privateInputs := CtxSplitCache.outerSuffix target.nonce target.context target.record.tag :: before.selected.1.privateInputs } ∧
      after.selected.2 = before.selected.2 ∧ after.others = before.others ∧ after.cache = cache := by
  exact ⟨rfl, rfl, rfl, rfl⟩

noncomputable def opening (crypto : Pqxdh.Crypto) (key : CtxKey) (target : CtxUnclaimedAcceptance.Target) :
    StateT SourceState ProbComp (Option Pqxdh.Bytes) := fun before =>
  (fun result => (result.1, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.after before target result.2)) <$>
    (simulateQ ctxRandomOracle (RawCtxSourceOpen.typedOpen crypto key target.nonce target.context target.record)).run before.cache

/-- Every supported actual source opening retains its attempt receipt, including a returned None from commitment or AEAD failure. -/
theorem attempt (crypto : Pqxdh.Crypto) (key : CtxKey) (target : CtxUnclaimedAcceptance.Target)
    (before : SourceState) (result : Option Pqxdh.Bytes × SourceState)
    (supported : result ∈ support ((opening crypto key target).run before)) :
    result.2.selected.1.rawAttempts = before.selected.1.rawAttempts + 1 := by
  simp only [opening, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact after_raw before target actual.2

noncomputable def finish (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    StateT SourceState ProbComp (RustM RegistrationBeaconRecordExecutor.Result) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor) then
    match parsed : RawCtxFrameDecoding.fromPayload (frame descriptor).payload with
    | none => pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))
    | some slices =>
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor seed <$> opening source.crypto key target
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

/-- The executable selected opening client has exactly the complete source operational journal for every malformed, modified, replayed or successful input. -/
theorem client (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : SourceState) :
    (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run before =
      (finish source descriptor key nonce seed).run before := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client_run]
  by_cases valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor)
  · simp only [finish, dite_eq_left valid]
    split
    · rename_i parsedNone
      split
      · rfl
      · rename_i slices parsedSome
        rw [parsedNone] at parsedSome
        cases parsedSome
    · rename_i slices parsedSome
      split
      · rename_i parsedNone
        rw [parsedSome] at parsedNone
        cases parsedNone
      · rename_i other parsedOther
        have same : slices = other := Option.some.inj (parsedSome.symm.trans parsedOther)
        cases same
        simp only [map_apply, opening, StateT.run, Functor.map_map, Prod.map, id_eq]
  · simp only [finish, dite_eq_right valid]
    rfl

/-- Erasing the private source journal gives the literal supplied-material current Finish and its exact ambient/cache state, through every opening and final admission result. -/
theorem joined_erase (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : PublicAgreement) (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
    (ambient : Auxiliary) (before : SourceState) :
    (RegistrationBeaconBoundSource.fromOutput source writer descriptor (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)).run (ambient, before.cache) =
      (fun result => (result.1, (ambient, result.2.cache))) <$> (finish source descriptor key nonce seed).run before := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.joined, client]

/-- The actual current root-selected record executor has that same full private journal; source key, nonce and consumed kernel are derived internally from its actual output. -/
theorem root_erase (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (erased : Std.Array U8 227#usize) (descriptor : PublicAgreement) (root : PqxdhSecretInputKdf.RootOutput)
    (ambient : Auxiliary) (before : SourceState) :
    (RegistrationBeaconRecordExecutor.execute source writer (RegistrationBeaconBoundSource.atRoot descriptor root)).run (ambient, before.cache) =
      (fun result => (result.1, (ambient, result.2.cache))) <$>
        (finish source descriptor
          (RawCtxSourceOpen.sourceKey (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor
            (PqxdhServerAuthKeySchedule.fromRoot source root)))
          (RawCtxSourceOpen.sourceNonce (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor
            (PqxdhServerAuthKeySchedule.fromRoot source root)))
          (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1,
            (PqxdhServerAuthKeySchedule.fromRoot source root).2)).run before := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.source source writer erased descriptor root ambient before, client]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.after_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.after_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.after_histories' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.after_histories

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.attempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.attempt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.joined_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.joined_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.root_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.root_erase
