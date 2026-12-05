-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource
/-! The selected initial record is followed by the original native receipt-aware publication compiler and original hidden installation. The common cache, platform state, signing receipt list and all restricted World effects survive the comparison. Source nonce freshness is local here and is discharged by the enclosing source-origin argument. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Reference)
variable {n : Nat} {W P E A B : Type}

noncomputable def evaluate {I S T : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (StateT S ProbComp)) (work : StateT T (OracleComp spec) A) :
    StateT (T × S) ProbComp A := fun before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ implementation (work.run before.1)).run before.2

private theorem evaluate_pure {I S T : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (StateT S ProbComp)) (value : A) :
    evaluate implementation (pure value : StateT T (OracleComp spec) A) = pure value := by
  funext before
  simp only [evaluate, StateT.run_pure, simulateQ_pure, map_pure]
  rfl

private theorem evaluate_bind {I S T : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (StateT S ProbComp)) (work : StateT T (OracleComp spec) A)
    (next : A → StateT T (OracleComp spec) B) :
    evaluate implementation (work >>= next) =
      (evaluate implementation work >>= fun value => evaluate implementation (next value)) := by
  funext before
  simp only [evaluate, StateT.run, StateT.monad_bind_def, StateT.bind, simulateQ_bind, map_bind, bind_map_left]

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem evaluate_map {I S T X Y : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (StateT S ProbComp)) (observe : X → Y)
    (work : StateT T (OracleComp spec) X) :
    evaluate implementation (observe <$> work) = observe <$> evaluate implementation work := by
  funext before
  simp only [evaluate, map_apply, simulateQ_map, Functor.map_map, StateT.run, Prod.map, id_eq]

/-- The joint interpreter preserves source sequencing and state, so existing literal source controller mapping laws apply without an extra execution premise. -/
theorem evaluate_hom {I S T : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (StateT S ProbComp)) :
    Cslib.IsMonadHom (StateT T (OracleComp spec)) (StateT (T × S) ProbComp) (evaluate implementation) :=
  .mk' (evaluate_pure implementation) (evaluate_bind implementation)

/-- Embedding a CTX-only record cannot inspect or change the separate restricted World state. -/
theorem ctx_program
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec A) (before : W × SourceState) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode crypto key) (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx work)).run before =
      (fun result => (result.1, (before.1, result.2))) <$>
        (simulateQ (sourceImpl true decode crypto key) work).run before.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.ctxLift, StateT.run, StateT.monad_bind_def, StateT.bind, bind_map_left, map_bind]
    apply bind_congr
    intro result
    exact ih result.1 (before.1, result.2)

def project (before : PublicState P × (W × SourceState)) : PublicState P × (W × CtxRO.QueryCache) :=
  (before.1, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project before.2)

/-- Lowered public work retains the complete native signing-receipt list and platform state, including after a failed publication or writer. -/
theorem lower_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : PublicState P × (W × SourceState)) :
    Prod.map id project <$> (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode crypto key) (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world) work).run (project before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.program_source world decode crypto key (work.run before.1) before.2
  have mapped := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) actual
  simpa only [evaluate, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower, StateT.run, Functor.map_map, Prod.map, id_eq, project] using mapped

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def record (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) :
    StateT (PublicState P) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) (Option (RustM RegistrationServerRecordExecutor.Result)) :=
  fun before => simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
      (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
      (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
      initial placeholder nonce RegistrationBoundPublication.fixedSeed).run before)

noncomputable def realRecord (erased : commitment.CommitmentTranscript)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (key : CtxKey) (nonce : CtxNonce) :
    StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp (RustM RegistrationServerRecordExecutor.Result) := fun before =>
  (fun result => (result.1, (result.2.1, (before.2.1, result.2.2)))) <$>
    (RegistrationNativePlatformBoundPublication.record
      (RegistrationNativePlatformSourceSealLower.sealing source view failure
        (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.platform (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))))
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.hashCallback
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash erased)
      (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.platform
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))) initial
      (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) RegistrationBoundPublication.fixedSeed)).run (before.1, before.2.2)

/-- The actual selected record reaches the same receipt/platform/cache state as the literal source record; every original allocation and record-writer outcome remains present. -/
theorem record_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (erased : commitment.CommitmentTranscript) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (key : CtxKey) (nonce : CtxNonce)
    (before : PublicState P × (W × SourceState)) (fresh : nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id project <$> (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode source.crypto key)
      (record allocation helper initial placeholder nonce)).run before =
      (fun result => (some result.1, result.2)) <$>
        (realRecord source view failure allocation helper erased initial key nonce).run (project before) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource.joined source view converted failure length
    (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size)) decode erased
    (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (RegistrationNativePlatformSourceCompletion.writeWith helper request))
    initial placeholder key nonce RegistrationBoundPublication.fixedSeed before.1 before.2.2 fresh
  have mapped := congrArg (Functor.map (fun result => (result.1, (result.2.1, (before.2.1, result.2.2))))) actual
  have embedded := ctx_program world decode source.crypto key
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
      (fun bytes size => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external (allocation bytes size))
      (fun request => RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.external
        (RegistrationNativePlatformSourceCompletion.writeWith helper request)) initial placeholder nonce
      RegistrationBoundPublication.fixedSeed).run before.1) before.2
  dsimp only [StateT.run] at embedded
  simpa only [evaluate, record, StateT.run, embedded, Functor.map_map, Prod.map, id_eq,
    project, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project, realRecord] using mapped

/-- The original native signer and encoder retain their complete internal receipt state. -/
noncomputable def publication
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (completed : RustM RegistrationServerRecordExecutor.Result) :
    StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n))
      (RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :=
  RegistrationNativePlatformServerPublication.continueResult completed fun response =>
    simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign writer)
      (RegistrationNativePlatformPublicationCompiler.program response)

omit primitive in
private theorem publication_lower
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

noncomputable def runWorld
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (work : OracleComp (EnvEffects n) A) : StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> (simulateQ world work).run before.2

omit primitive in
private theorem world_program
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) (before : W × SourceState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work)).run before =
      (simulateQ world work).run (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project before) := by
  rw [← QueryImpl.simulateQ_compose]
  apply map_run_simulateQ_eq_of_query_map_eq _ _ RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project _ work before
  intro query state
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world,
    simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift, StateT.run,
    Functor.map_map, Prod.map, id_eq, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project]
  exact id_map _

noncomputable def following
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : PqxdhRecordLiftInterface.Slot n)
    (completed : RustM RegistrationServerRecordExecutor.Result) :
    StateT (PublicState P) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n))
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := do
  let published ← RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower (publication source sign writer completed)
  StateT.lift (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
    (RegistrationHiddenInstall.after control slot published))

noncomputable def realFollowing
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : PqxdhRecordLiftInterface.Slot n)
    (completed : RustM RegistrationServerRecordExecutor.Result) :
    StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := do
  let published ← evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.realEffects world)
    (publication source sign writer completed)
  runWorld world (RegistrationHiddenInstall.after control slot published)

omit primitive in
/-- Complete source signing, encoding and hidden installation have exactly the same native receipts, platform state, World and shared cache, including every failed prefix. -/
theorem following_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder) (key : CtxKey)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : PqxdhRecordLiftInterface.Slot n)
    (completed : RustM RegistrationServerRecordExecutor.Result) (before : PublicState P × (W × SourceState)) :
    Prod.map id project <$> (evaluate
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode source.crypto key)
      (following source sign writer control slot completed)).run before =
      (realFollowing source world sign writer control slot completed).run (project before) := by
  unfold following realFollowing
  rw [evaluate_bind]
  simp only [StateT.run_bind, map_bind]
  trans ((evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode source.crypto key)
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower (publication source sign writer completed))).run before >>= fun result =>
    (runWorld world (RegistrationHiddenInstall.after control slot result.1)).run (project result.2))
  · apply bind_congr
    intro result
    have actual := world_program world decode source.crypto key
      (RegistrationHiddenInstall.after control slot result.1) result.2.2
    have mapped := congrArg (Functor.map (fun value => (value.1, (result.2.1, value.2)))) actual
    simpa only [evaluate, lift_apply, simulateQ_map, map_apply,
      Functor.map_map, Prod.map, id_eq, project, runWorld, StateT.run] using mapped
  · have transported := congrArg (fun action => action >>= fun result =>
      (runWorld world (RegistrationHiddenInstall.after control slot result.1)).run result.2)
      (lower_source world decode source.crypto key (publication source sign writer completed) before)
    simpa only [bind_map_left, Prod.map, id_eq] using transported

noncomputable def realSelected
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (key : CtxKey) :
    StateT (PublicState P × (W × CtxRO.QueryCache)) ProbComp
      (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8)))) := do
  let completed ← realRecord source view failure allocation helper erased initial key reference.nonce
  some <$> realFollowing source world sign writer control reference.slot completed

omit primitive in
private theorem selected_body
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

/-- The selected Server path compiles its entire actual initial record, native signer, late encoder and hidden installation while preserving the receipt list, P, World and shared cache. No whole-callback source equation is assumed. -/
theorem selected_source
    (world : QueryImpl (EnvEffects n) (StateT (W × CtxRO.QueryCache) ProbComp))
    (decode : RawDecoder)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) (key : CtxKey)
    (before : PublicState P × (W × SourceState)) (fresh : reference.nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id project <$> (evaluate
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
        control initial reference placeholder)).run before =
      (realSelected source view failure allocation helper world erased sign writer control initial reference key).run (project before) := by
  rw [selected_body, evaluate_bind]
  simp only [StateT.run_bind, map_bind]
  let rest : Option (RustM RegistrationServerRecordExecutor.Result) →
      PublicState P × (W × CtxRO.QueryCache) →
      ProbComp (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) × PublicState P × (W × CtxRO.QueryCache)) :=
    fun optional state => match optional with
    | none => pure (none, state)
    | some completed => (fun result => (some result.1, result.2)) <$>
        (realFollowing source world sign writer control reference.slot completed).run state
  trans ((evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.implementation world decode source.crypto key)
    (record allocation helper initial placeholder reference.nonce)).run before >>= fun result => rest result.1 (project result.2))
  · apply bind_congr
    intro result
    cases found : result.1 with
    | none => simp only [evaluate_pure, StateT.run_pure, map_pure, rest, Prod.map, id_eq]
    | some completed =>
      have actual := following_source source world decode key sign writer control reference.slot completed result.2
      have mapped := congrArg (Functor.map (fun value => (some value.1, value.2))) actual
      simpa only [found, evaluate_map, map_apply, Functor.map_map, Prod.map, id_eq, rest, StateT.run] using mapped
  · have transported := congrArg (fun action => action >>= fun result => rest result.1 result.2)
      (record_source source view failure allocation helper world decode converted length erased initial placeholder key reference.nonce before fresh)
    simpa only [bind_map_left, Prod.map, id_eq, rest, realSelected, StateT.run_bind, StateT.run_map,
      map_bind] using transported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.lower_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.lower_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.following_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.following_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource.evaluate_hom
