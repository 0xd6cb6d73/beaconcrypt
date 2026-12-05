-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete
/-! Actual typed initial opening with its complete operational history and original World commitment charge. Source-only material remains outside the executable selected opening client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State ctx)
open RegistrationBeaconBoundSource (PublicAgreement frame)
variable {n : Nat}

noncomputable def opening (crypto : Pqxdh.Crypto) (key : CtxKey) (target : CtxUnclaimedAcceptance.Target) :
    StateT (State n) ProbComp (Option Pqxdh.Bytes) := fun before =>
  (fun result => (result.1,
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.charge .hash before.1,
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.after before.2 target result.2))) <$>
    (simulateQ ctxRandomOracle (RawCtxSourceOpen.typedOpen crypto key target.nonce target.context target.record)).run before.2.cache

/-- The fixed framed selected raw query is the actual source typed opening with its original World hash charge and complete raw/private journal, including None replies. -/
theorem opening_source (crypto : Pqxdh.Crypto) (key : CtxKey)
    (target : CtxUnclaimedAcceptance.Target) (before : State n) :
    (simulateQ (ctx RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall
        (RegistrationNativePlatformPublicAdapterCtxTargetFraming.encode target))).run before =
      (opening crypto key target).run before := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.framed_source crypto key target before.2
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall, simulateQ_spec_query, StateT.run] at actual
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.rawCall, simulateQ_spec_query,
    ctx, StateT.run, actual, Functor.map_map, opening,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx,
    RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest,
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode_encode, Option.isSome_some, ite_true]


noncomputable def finish (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) :
    StateT (State n) ProbComp (RustM RegistrationBeaconRecordExecutor.Result) :=
  if valid : RawCtxReceive.ValidFrame descriptor.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes descriptor.binding.associated_data) (frame descriptor) then
    match parsed : RawCtxFrameDecoding.fromPayload (frame descriptor).payload with
    | none => pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))
    | some slices =>
      let target := RawCtxKeyFreeDecoder.target nonce 1#u64 (frame descriptor)
        (PqxdhRefinement.absBytes descriptor.binding.associated_data) slices parsed valid.2.2
      RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.finish descriptor seed <$> opening source.crypto key target
  else pure (.ok (.Err ⟨descriptor.candidate.server_binding.identity_key_id⟩))

/-- The complete selected sequence-one source observation retains the original World charge, full operational journal and corrected native result through malformed, modified, replayed and successful inputs. -/
theorem client_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (descriptor : PublicAgreement)
    (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : State n) :
    (simulateQ (ctx RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run before =
      (finish source descriptor key nonce seed).run before := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client finish
  split
  · split
    · rename_i parsedNone
      split
      · simp only [simulateQ_pure, StateT.run_pure]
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
        simp only [simulateQ_map, StateT.run_map]
        rw [opening_source]
  · simp only [simulateQ_pure, StateT.run_pure]

/-- Every supported reached source opening preserves its genuine attempt receipt and actual World hash charge, including commitment and AEAD failure. -/
theorem attempt (crypto : Pqxdh.Crypto) (key : CtxKey) (target : CtxUnclaimedAcceptance.Target)
    (before : State n) (result : Option Pqxdh.Bytes × State n)
    (supported : result ∈ support ((opening crypto key target).run before)) :
    result.2.2.selected.1.rawAttempts = before.2.selected.1.rawAttempts + 1 ∧
      result.2.1 = RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.charge .hash before.1 := by
  simp only [opening, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  exact ⟨RegistrationNativePlatformPublicAdapterInitialPayloadOpeningJournal.after_raw before.2 target actual.2, rfl⟩

/-- Erasing only the source operational journal gives the literal current supplied-material opening program on its actual charged World/cache for every frame and opening result. -/
theorem source_erase (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : PublicAgreement) (key : CtxKey) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed)
    (before : State n) :
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.world
      (RegistrationBeaconRecordSourceProgram.fromOutput source writer descriptor
        (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed))).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project before) =
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project <$>
        (finish source descriptor key nonce seed).run before := by
  rw [← client_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.body_source source writer descriptor key nonce seed before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.opening_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.opening_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.attempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.attempt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.source_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageOpeningJournal.source_erase
