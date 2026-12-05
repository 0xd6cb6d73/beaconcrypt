-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord
/-! The complete unfiltered Server source stage retains full operational history, original native signing receipts, platform effects, World charge and common cache. Its source-only key is absent from the executable compiler. Only selected public-input instrumentation is normalized. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Reference Choice)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (ctx implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom publication record following)
variable {n : Nat} {P E A : Type}

def normalize (before : PublicState P × State n) : PublicState P × State n := (before.1, erase before.2)

noncomputable def sourceRecord
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (key : CtxKey) (nonce : CtxNonce) :
    StateT (PublicState P × State n) ProbComp (Option (RustM RegistrationServerRecordExecutor.Result)) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordJournal.record source
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial (key, nonce) RegistrationBoundPublication.fixedSeed

private theorem ctx_program (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) :
    simulateQ (implementation (n := n) decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx work) =
      simulateQ (ctx decode crypto key) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx,
    simulateQ_spec_query, implementation]

/-- The exact receipt-preserving selected record has the complete charged source journal at every nonce, without a freshness premise. -/
theorem record_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (key : CtxKey) (nonce : CtxNonce) (before : PublicState P × State n) :
    (evaluate (implementation decode source.crypto key)
      (record allocation helper initial placeholder nonce)).run before =
      (sourceRecord source allocation helper initial key nonce).run before := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageRecord.joined_client source decode
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial placeholder key nonce RegistrationBoundPublication.fixedSeed before
  simpa only [evaluate, record, StateT.run, ctx_program, sourceRecord] using actual


private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

noncomputable def runWorld (work : OracleComp (EnvEffects n) A) : StateT (PublicState P × State n) ProbComp A :=
  fun before => (fun result => (result.1, (before.1, result.2))) <$>
    (simulateQ (fun query => RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.source (.inl query)) work).run before.2

private theorem environment_program (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) :
    simulateQ (implementation decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work) =
    simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.implementation decode crypto key)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  rfl

private theorem installation_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) (before : PublicState P × State n) :
    Prod.map id normalize <$>
      (evaluate (implementation decode crypto key)
        (StateT.lift (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work))).run before =
      (runWorld work).run (normalize before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.environment_source decode crypto key work before.2
  rw [← environment_program] at actual
  have mapped := congrArg (Functor.map (fun result => (result.1, (before.1, result.2)))) actual
  simpa only [evaluate, lift_apply, simulateQ_map, map_apply, StateT.run, Functor.map_map, Prod.map, id_eq,
    normalize, runWorld] using mapped

private theorem lower_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : PublicState P × State n) :
    Prod.map id normalize <$>
      (evaluate (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.source work).run (normalize before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.lower_source decode crypto key work before

noncomputable def sourceFollowing (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n) (completed : RustM RegistrationServerRecordExecutor.Result) :
    StateT (PublicState P × State n) ProbComp (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := do
  let published ← evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.source
    (publication source sign writer completed)
  runWorld (RegistrationHiddenInstall.after control slot published)

/-- Literal native signing, response encoding and source installation preserve the full operational journal and original receipts/P/World/cache for every record and publication outcome. -/
theorem following_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder) (key : CtxKey)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n) (completed : RustM RegistrationServerRecordExecutor.Result)
    (before : PublicState P × State n) :
    Prod.map id normalize <$>
      (evaluate (implementation decode source.crypto key)
        (following source sign writer control slot completed)).run before =
      (sourceFollowing source sign writer control slot completed).run (normalize before) := by
  unfold following sourceFollowing
  rw [(evaluate_hom _).map_bind]
  simp only [StateT.run_bind, map_bind]
  trans ((evaluate (implementation decode source.crypto key)
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower (publication source sign writer completed))).run before >>= fun result =>
      (runWorld (RegistrationHiddenInstall.after control slot result.1)).run (normalize result.2))
  · apply bind_congr
    intro result
    exact installation_source decode source.crypto key (RegistrationHiddenInstall.after control slot result.1) result.2
  · have actual := congrArg (fun action => action >>= fun result =>
      (runWorld (RegistrationHiddenInstall.after control slot result.1)).run result.2)
      (lower_source decode source.crypto key
        (publication source sign writer completed) before)
    simpa only [bind_map_left, Prod.map, id_eq, normalize] using actual


noncomputable def selected (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (key : CtxKey) :
    StateT (PublicState P × State n) ProbComp (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) := fun before => do
  let completed ← (sourceRecord source allocation helper initial key reference.nonce).run before
  match completed.1 with
  | none => pure (none, normalize completed.2)
  | some completedValue => (fun result => (some result.1, result.2)) <$>
      (sourceFollowing source sign writer control reference.slot completedValue).run (normalize completed.2)

private theorem publication_lower
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (completed : RustM RegistrationServerRecordExecutor.Result) :
    RegistrationNativePlatformServerPublication.continueResult completed (fun response =>
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
        (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
          (RegistrationNativePlatformPublicationCompiler.program response))) =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower (publication (n := n) source sign writer completed) := by
  cases completed with
  | fail error | div =>
    funext before
    simp only [publication, RegistrationNativePlatformServerPublication.continueResult,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run_pure, simulateQ_pure]
    rfl
  | ok value => cases value with
    | Err previous =>
      funext before
      simp only [publication, RegistrationNativePlatformServerPublication.continueResult,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run_pure, simulateQ_pure]
      rfl
    | Ok pending => rfl

private theorem selected_body
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
      control initial reference placeholder =
      (do match ← record (n := n) allocation helper initial placeholder reference.nonce with
          | none => pure none
          | some completed => some <$> following source sign writer control reference.slot completed) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected
  change (record allocation helper initial placeholder reference.nonce >>= _) = _
  apply bind_congr
  intro optional
  cases optional with
  | none => rfl
  | some completed =>
    dsimp only
    rw [publication_lower]
    simp only [following, map_eq_bind_pure_comp, bind_assoc]
    rfl

/-- The whole actual selected Server stage equals its full source journal through allocation, source sealing, signing, encoding and installation, at every nonce and every native outcome. -/
theorem selected_source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) (key : CtxKey)
    (before : PublicState P × State n) :
    Prod.map id normalize <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
          control initial reference placeholder)).run before =
      (selected source allocation helper sign writer control initial reference key).run before := by
  rw [selected_body, (evaluate_hom _).map_bind]
  simp only [StateT.run_bind, map_bind]
  trans ((evaluate (implementation decode source.crypto key)
    (record allocation helper initial placeholder reference.nonce)).run before >>= fun result =>
      match result.1 with
      | none => pure (none, normalize result.2)
      | some completed => (fun actual => (some actual.1, actual.2)) <$>
          (sourceFollowing source sign writer control reference.slot completed).run (normalize result.2))
  · apply bind_congr
    intro result
    cases found : result.1 with
    | none => simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
    | some completed =>
      have actual := congrArg (Functor.map (fun value => (some value.1, value.2)))
        (following_source source decode key sign writer control reference.slot completed result.2)
      simpa only [(evaluate_hom _).map_map, StateT.run_map, map_apply, found, Functor.map_map, Prod.map, id_eq] using actual
  · rw [record_source]
    rfl


variable [primitive : AdapterSealPrimitive.Operations]

noncomputable def branch
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (key : CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) (choice : Choice n) :
    StateT (PublicState P × State n) ProbComp (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) := fun before =>
  match choice with
  | .known output => (fun result => (some result.1, result.2)) <$>
      (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.source
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.known output))).run (normalize before)
  | .hidden reference =>
      if reference.slot.val = selectedSlot then (selected source allocation helper sign writer control initial reference key).run before
      else (fun result => (some result.1, result.2)) <$>
        (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicJournal.source
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩))).run (normalize before)

/-- Every actual material branch retains the complete charged operational source journal. Known and other-hidden branches execute the literal native body, and the selected branch executes actual sealing on every nonce. -/
theorem branch_source
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (key : CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (before : PublicState P × State n) :
    Prod.map id normalize <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice)).run before =
      (branch source view failure allocation erased helper sign writer selectedSlot knownKeys key control initial choice).run before := by
  cases choice with
  | known output =>
    have actual := congrArg (Functor.map (fun result => (some result.1, result.2)))
      (lower_source decode source.crypto key
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer control initial (.known output)) before)
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known, branch,
      (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq, normalize, StateT.run] using actual
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, branch, ite_eq_left same, StateT.run]
      exact selected_source source decode allocation helper sign writer control initial reference placeholder key before
    · have actual := congrArg (Functor.map (fun result => (some result.1, result.2)))
        (lower_source decode source.crypto key
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩)) before)
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other, branch, ite_eq_right same,
        (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq, normalize, StateT.run] using actual

/-- The complete unfiltered operational journal erases to the literal current native record/publication/install branch with its exact receipts, platform, World ledger and cache. -/
theorem selected_erase
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) (key : CtxKey)
    (before : PublicState P × State n) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject <$>
      (selected source allocation helper sign writer control initial reference key).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.realEffects
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial (.hidden ⟨reference.slot, (key, reference.nonce)⟩))).run
              (RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject before) := by
  rw [← selected_source source decode allocation helper sign writer control initial reference placeholder key before]
  simp only [Functor.map_map, Prod.map, id_eq, normalize,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.publicProject,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project,
    erase, RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame.erase]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.selected_source source view failure allocation erased helper sign writer
    converted length decode control initial reference placeholder key before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.following_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.following_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.branch_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.selected_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerJournal.selected_erase
