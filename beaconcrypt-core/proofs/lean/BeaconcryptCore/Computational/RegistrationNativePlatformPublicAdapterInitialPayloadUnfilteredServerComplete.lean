-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects
/-! The literal Server initial record, receipt-aware native publication and hidden installation are joined to the charged selected CTX stage. Known and nonselected hidden branches remain original source code. No selected nonce filter is applied; repeated source seals remain genuine events for the separate nonce comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open PqxdhRecordLiftInterface (EnvEffects Slot)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Reference Choice)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View project publicProject actualView world realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom publication record following)
variable {n : Nat} {P E A : Type}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem monad_lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (monadLift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem environment_query (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (query : (EnvEffects n).Domain) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world query)).run before =
      (world query).run (project before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world, simulateQ_spec_query,
    implementation, RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.worldLift,
    StateT.run, Functor.map_map, Prod.map, id_eq, project,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageEffectsSource.project]
  exact id_map _

/-- Every source installation capability preserves its original effect charge and full projected World/cache state. -/
theorem environment_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : OracleComp (EnvEffects n) A) (before : State n) :
    Prod.map id project <$>
      (simulateQ (implementation decode crypto key)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world work)).run before =
      (simulateQ world work).run (project before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact map_run_simulateQ_eq_of_query_map_eq _ _ project (environment_query decode crypto key) work before

noncomputable def sourceFollowing
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n) (completed : RustM RegistrationServerRecordExecutor.Result) :
    StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n))
      (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) := do
  let published ← publication source sign writer completed
  simulateQ RegistrationNativePlatformEffectCompiler.effect (RegistrationHiddenInstall.after control slot published)

private theorem install_effects (control : pqxdh.ServerState) (slot : Slot n)
    (published : registration.PublishedServerResponse (alloc.vec.Vec U8)) :
    simulateQ realEffects
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.effectLift
        (RegistrationHiddenInstall.install control slot published)) =
      simulateQ world (RegistrationHiddenInstall.install control slot published) := by
  cases prepared : peer.begin_peer_insert control published with
  | fail error | div => simp only [RegistrationHiddenInstall.install, prepared]; rfl
  | ok result => cases result with
    | Err previous => simp only [RegistrationHiddenInstall.install, prepared]; rfl
    | Ok pending =>
      rw [RegistrationHiddenInstall.install_native control slot published pending prepared]
      rfl

private theorem after_effects (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :
    simulateQ realEffects
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.effectLift
        (RegistrationHiddenInstall.after control slot published)) =
      simulateQ world (RegistrationHiddenInstall.after control slot published) := by
  cases published with
  | fail error | div => rfl
  | ok result => cases result with
    | Err previous => rfl
    | Ok published => exact install_effects control slot published

private theorem installation_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)))
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode crypto key)
        (StateT.lift (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
          (RegistrationHiddenInstall.after control slot published)))).run before =
      (evaluate realEffects
        (simulateQ RegistrationNativePlatformEffectCompiler.effect
          (RegistrationHiddenInstall.after control slot published))).run (publicProject before) := by
  have actual := environment_source decode crypto key (RegistrationHiddenInstall.after control slot published) before.2
  have mapped := congrArg (Functor.map (fun value => (value.1, (before.1, value.2)))) actual
  have lifted : RegistrationNativePlatformEffectCompiler.effect (n := n) (Platform := PublicState P) =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.effectLift.liftTarget
        (StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n))) := rfl
  rw [lifted, simulateQ_liftTarget]
  simpa only [evaluate, lift_apply, monad_lift_apply, simulateQ_map, map_apply, StateT.run, Functor.map_map, Prod.map, id_eq,
    publicProject, after_effects] using mapped

private theorem native_lower_source (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (work : StateT (PublicState P) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) A)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower work)).run before =
      (evaluate realEffects work).run (publicProject before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageEffects.lower_source]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.lower_source decode crypto key work before

/-- Original native signing, encoding, refusal and insertion preserve all receipts, platform state, source effects and cache after every initial-record outcome. -/
theorem following_source
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder) (key : CtxKey)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (slot : Slot n) (completed : RustM RegistrationServerRecordExecutor.Result)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode source.crypto key)
        (following source sign writer control slot completed)).run before =
      (evaluate realEffects (sourceFollowing source sign writer control slot completed)).run (publicProject before) := by
  unfold following sourceFollowing
  rw [(evaluate_hom _).map_bind, (evaluate_hom _).map_bind]
  simp only [StateT.run_bind, map_bind]
  trans ((evaluate (implementation decode source.crypto key)
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower (publication source sign writer completed))).run before >>= fun result =>
      (evaluate realEffects (simulateQ RegistrationNativePlatformEffectCompiler.effect
        (RegistrationHiddenInstall.after control slot result.1))).run (publicProject result.2))
  · apply bind_congr
    intro result
    exact installation_source decode source.crypto key control slot result.1 result.2
  · have actual := congrArg (fun action => action >>= fun result =>
      (evaluate realEffects (simulateQ RegistrationNativePlatformEffectCompiler.effect
        (RegistrationHiddenInstall.after control slot result.1))).run result.2)
      (native_lower_source decode source.crypto key
        (publication source sign writer completed) before)
    simpa only [bind_map_left, Prod.map, id_eq] using actual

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

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The complete selected Server source record, signature, encoder and hidden installation retain their original receipts, P, World ledger and shared cache, across every Rust result. -/
theorem selected_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (decode : RawDecoder) (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (reference : Reference n) (placeholder : ratchet.RatchetMaterial) (key : CtxKey)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected source allocation helper sign writer
          control initial reference placeholder)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial (.hidden ⟨reference.slot, (key, reference.nonce)⟩))).run (publicProject before) := by
  have literal := RegistrationNativePlatformPublicAdapterInitialPayloadStageBranchSource.branch_body
    source view failure allocation erased helper sign writer control initial reference key
  change RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
    control initial (.hidden ⟨reference.slot, (key, reference.nonce)⟩) =
      (do let completed ← RegistrationNativePlatformBoundCompiler.liftPlatform
            (RegistrationNativePlatformRecordCompiler.record source view failure allocation erased helper initial
              (PqxdhDeploymentHiddenLayout.joinOutput (key, reference.nonce) RegistrationBoundPublication.fixedSeed))
          sourceFollowing source sign writer control reference.slot completed) at literal
  rw [literal, selected_body, (evaluate_hom _).map_bind, (evaluate_hom _).map_bind]
  simp only [StateT.run_bind, map_bind]
  let rest : Option (RustM RegistrationServerRecordExecutor.Result) → PublicState P × View n →
      ProbComp (Option (RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))) × PublicState P × View n) :=
    fun optional state => match optional with
    | none => pure (none, state)
    | some completed => (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects (sourceFollowing source sign writer control reference.slot completed)).run state
  trans ((evaluate (implementation decode source.crypto key)
    (record allocation helper initial placeholder reference.nonce)).run before >>= fun result => rest result.1 (publicProject result.2))
  · apply bind_congr
    intro result
    cases found : result.1 with
    | none =>
      simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, rest, Prod.map, id_eq]
    | some completed =>
      have actual := following_source source decode key sign writer control reference.slot completed result.2
      have mapped := congrArg (Functor.map (fun value => (some value.1, value.2))) actual
      simpa only [found, (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq, rest, StateT.run] using mapped
  · have actual := congrArg (fun action => action >>= fun result => rest result.1 result.2)
      (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredRecordReceipts.joined source view failure allocation erased helper
        converted length decode initial placeholder key reference.nonce before)
    simpa only [bind_map_left, Prod.map, id_eq, rest, map_bind] using actual

/-- Every material branch is the literal original source branch. No freshness receipt or successful-source premise is imposed. -/
theorem branch_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (decode : RawDecoder) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (key : CtxKey)
    (before : PublicState P × State n) :
    Prod.map id publicProject <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice)).run before =
      (fun result => (some result.1, result.2)) <$>
        (evaluate realEffects
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial
              (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice))).run
                (publicProject before) := by
  cases choice with
  | known output =>
    have actual := native_lower_source decode source.crypto key
      (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
        control initial (.known output)) before
    have observed := congrArg (Functor.map (fun result => (some result.1, result.2))) actual
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch,
      RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known,
      RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice,
      (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq] using observed
  | hidden reference =>
    by_cases same : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left same,
        RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice]
      exact selected_source source view failure allocation erased helper sign writer converted length decode control initial
        reference placeholder key before
    · have actual := native_lower_source decode source.crypto key
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.hidden ⟨reference.slot, (knownKeys reference.slot.val, reference.nonce)⟩)) before
      have observed := congrArg (Functor.map (fun result => (some result.1, result.2))) actual
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right same,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other,
        RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice,
        (evaluate_hom _).map_map, StateT.run_map, map_apply, Functor.map_map, Prod.map, id_eq] using observed

/-- The checked source branch cannot set the private nonce stop, and it preserves an earlier stop through every native refusal, failure or divergence. -/
theorem dispatch_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength source.crypto)
    (decode : RawDecoder) (selectedSlot : Nat) (knownKeys : Nat → CtxKey)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (placeholder : ratchet.RatchetMaterial) (choice : Choice n) (key : CtxKey)
    (before : (PublicState P × Bool) × State n) :
    (fun result => (result.1, ((result.2.1.1, result.2.1.2), project result.2.2))) <$>
      (evaluate (implementation decode source.crypto key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer
          selectedSlot knownKeys control initial placeholder choice)).run before =
      (fun result => (result.1, ((result.2.1, before.1.2), result.2.2))) <$>
        (evaluate realEffects
          (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
            control initial
              (RegistrationNativePlatformPublicAdapterInitialPayloadFinishStageComplete.restoreChoice key selectedSlot knownKeys choice))).run
                (publicProject (before.1.1, before.2)) := by
  have actual := branch_source source view failure allocation erased helper sign writer converted length decode
    selectedSlot knownKeys control initial placeholder choice key (before.1.1, before.2)
  have observed := congrArg (Functor.map (fun result => match result.1 with
    | none => ((.ok (.Err control) : RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))), ((result.2.1, true), result.2.2))
    | some value => (value, ((result.2.1, before.1.2), result.2.2)))) actual
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, evaluate, StateT.run,
    simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq, publicProject] at observed ⊢
  convert observed using 1
  congr 1
  funext result
  cases result.1.1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.environment_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.environment_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.following_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.following_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.branch_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.dispatch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredServerComplete.dispatch_source
