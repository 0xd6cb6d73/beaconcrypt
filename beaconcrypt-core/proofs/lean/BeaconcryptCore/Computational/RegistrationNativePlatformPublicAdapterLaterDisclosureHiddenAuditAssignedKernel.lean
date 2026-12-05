-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditAssignedEnvironment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildFrontendSource

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Seed materialization at the actual entry-fed Server kernel site. The internally maintained graph supplies the seed only when the actual D2 slot exists; literal and full-output overflow branches remain concrete. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

private theorem known_install_seed {Encoded : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (control : pqxdh.ServerState) (published : registration.PublishedServerResponse Encoded) :
    simulateQ (seedEffects seeds) (RegistrationNativePairedServerService.knownInstall control published) =
      RegistrationNativePairedServerService.knownInstall control published := by
  cases prepared : peer.begin_peer_insert control published with
  | fail error =>
    simp only [RegistrationNativePairedServerService.knownInstall, prepared]
    rfl
  | div =>
    simp only [RegistrationNativePairedServerService.knownInstall, prepared]
    rfl
  | ok result => cases result with
    | Err previous =>
      simp only [RegistrationNativePairedServerService.knownInstall, prepared]
      rfl
    | Ok pending =>
      rw [RegistrationNativePairedServerService.knownInstall_native control published pending prepared]
      simp only [simulateQ_bind, simulateQ_spec_query, seedEffects, simulateQ_pure]

private theorem known_after_seed {Encoded : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (control : pqxdh.ServerState) (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    simulateQ (seedEffects seeds) (RegistrationNativePairedServerService.knownAfter control published) =
      RegistrationNativePairedServerService.knownAfter control published := by
  cases published with
  | fail error => rfl
  | div => rfl
  | ok result => cases result with
    | Err previous => rfl
    | Ok published => exact known_install_seed seeds control published

private noncomputable def seedState {S A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A) :
    StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n) A :=
  StateT.mapHom (simulateQ' (seedEffects seeds)) work

private theorem seedState_hom {S : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed) :
    Cslib.IsMonadHom (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n))
      (StateT S (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) (seedState seeds) :=
  (StateT.mapHom (σ := S) (simulateQ' (seedEffects seeds))).isMonadHom

private theorem hash_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (request : registration.HashRequest) :
    seedState seeds (StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request) :
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.M n P _) =
    StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request) := by
  funext before
  change simulateQ (seedEffects seeds)
    ((StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request) :
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.M n P _).run before) = _
  simp only [StateT.run_lift, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv,
    simulateQ_bind, simulateQ_spec_query, seedEffects, simulateQ_pure]
  rfl

private theorem pin_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (current : session.ServerAuthenticationPin) :
    seedState seeds (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin (n := n) (P := P) current) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin current := rfl

private theorem present_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (keyId : U64) :
    seedState seeds (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present (n := n) (P := P) keyId) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present keyId := by
  funext before
  change simulateQ (seedEffects seeds)
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present keyId).run before) = _
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present, StateT.run_lift,
    simulateQ_bind, simulateQ_spec_query, seedEffects, simulateQ_pure]
  rfl

private theorem reserve_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (reserve : StateT P ProbComp Bool) :
    seedState seeds (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve (n := n) reserve) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve reserve := by
  funext before
  change simulateQ (seedEffects seeds)
    ((fun result => (result.1, (before.1, result.2))) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (reserve.run before.2)) = _
  rw [simulateQ_map, coins_seed_neutral]
  rfl

section Server
variable {E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private def envLift : QueryImpl (EnvEffects n) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) :=
  fun query => (RegistrationNativePlatformEffectCompiler.Spec n).query (.inl query)

private theorem target_after_run {A : Type}
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (work : OracleComp (EnvEffects n) A) (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
      (simulateQ RegistrationNativePlatformPairedServerCompiler.forward work)).run before =
      (fun result => (result, before)) <$> simulateQ envLift work := by
  rw [← QueryImpl.simulateQ_compose]
  have same : RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output ∘ₛ
      RegistrationNativePlatformPairedServerCompiler.forward =
      (envLift.liftTarget (StateT (RegistrationNativePlatformBoundCompiler.PublicState P)
        (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)))) := rfl
  rw [same, simulateQ_liftTarget]
  change (simulateQ envLift work >>= fun value => pure (value, before)) = _
  exact bind_pure_comp _ _

omit primitive in
private theorem collapse_after {A : Type}
    (work : OracleComp (EnvEffects n) A) :
    simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      (simulateQ (envLift (n := n)) work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, envLift,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect]
    exact bind_congr ih

private theorem paired_stage_run {A : Type}
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (after : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)) → OracleComp (EnvEffects n) A)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
      (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
        (do
          let published ← OracleComp.lift ((RegistrationNativePlatformPairedServerCompiler.WorkSpec n).query (.inl ()))
          simulateQ RegistrationNativePlatformPairedServerCompiler.forward (after published)))).run before =
      (do
        let published ← simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
          ((RegistrationNativePlatformBoundCompiler.compile source view failure allocation erased helper sign writer initial output).run before)
        let reply ← after published.1
        pure (reply, published.2)) := by
  change simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
    ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
      (do
        let published ← OracleComp.lift ((RegistrationNativePlatformPairedServerCompiler.WorkSpec n).query (.inl ()))
        simulateQ RegistrationNativePlatformPairedServerCompiler.forward (after published))).run before) = _
  simp only [simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPairedServerCompiler.target,
    StateT.run_bind, target_after_run, simulateQ_map, collapse_after, bind_pure_comp]
  rfl

/-- The entire known publication branch is seed-neutral, for arbitrary concrete output and every publication/insertion failure or refusal. -/
theorem server_known_branch_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.known output))).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.known output))).run before := by
  simp only [RegistrationNativePlatformServerRestrictedService.branch, RegistrationNativePlatformPairedServerCompiler.known]
  rw [paired_stage_run]
  simp only [simulateQ_bind, simulateQ_pure]
  rw [server_publication_effects]
  apply bind_congr
  intro published
  rw [known_after_seed]

/-- The complete actual service materializes to its original known branch under the internally assigned graph at an actual received reference. No slot/success premise is required on the total result. -/
theorem server_service_assigned_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (entry : State n mlSource KemSK P)
    (control : pqxdh.ServerState) (reference : Key) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P)
    (received : reference ∈ entry.inFlight) (graph : EntrySeedsAgree seeds entry) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf true) source view failure allocation erased helper sign writer hmac entry control reference initial).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (slotOf false) source view failure allocation erased helper sign writer hmac entry control reference initial).run before := by
  cases cached : lookup source hmac entry.entries reference with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, cached]
    change simulateQ (seedEffects seeds) (pure ((.ok (.Err control) : RustM (RegistrationHiddenInstall.Result (alloc.vec.Vec U8))), before)) = _
    rfl
  | some output =>
    cases assigned : slotOf true entry reference with
    | none =>
      have knownSlot : slotOf false entry reference = none := rfl
      simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, cached, assigned, knownSlot,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf]
        using server_known_branch_seed source view failure allocation erased helper sign writer seeds control initial output before
    | some slot =>
      exact server_callback_seed source view failure allocation erased helper sign writer seeds hmac entry control reference initial
        before output slot cached received assigned graph

/-- The actual one-use Build frontend materializes to its known callback. Its live store supplies the exact received-reference premise internally at the sole service call. -/
theorem server_frontend_assigned_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (reservePeer : StateT P ProbComp Bool) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : State n mlSource KemSK P) (graph : EntrySeedsAgree seeds entry) (live : FlightRefs entry)
    (handle : Nat) (application : Option (Slice U8)) :
    seedState seeds
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf true) source view failure allocation
        erased reservePeer sign helper writer hmac entry handle application).run entry.front) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf false) source view failure allocation
        erased reservePeer sign helper writer hmac entry handle application).run entry.front := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
  rw [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_frontend_map (seedState_hom seeds)]
  simp only [hash_seed, pin_seed, reserve_seed, present_seed]
  apply RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_congr
  intro ready present control initial
  funext before
  exact server_service_assigned_seed source view failure allocation erased helper sign writer seeds hmac entry control ready.reference initial
    before (live ready present) graph

end Server

section Build
variable {E I : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : PqxdhSecretInputKdf.HmacSha512)

/-- The complete actual Build has the exact known source under seed materialization. It retains its whole reached source state and every failed/refused publication reply. The assigned graph and live store are supplied by the actual fixed-table run. -/
theorem world_build_assigned_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (graph : EntrySeedsAgree seeds before) (live : FlightRefs before) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build (slotOf true) setup credential view failure allocation
        erased reservePeer helper writer hmac handle application).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build (slotOf false) setup credential view failure allocation
        erased reservePeer helper writer hmac handle application).run before := by
  have front := congrArg (fun work => work.run (before.world.world.2, before.platform))
    (server_frontend_assigned_seed setup.source view failure allocation erased helper
      (RegistrationNativeMldsa.owned mlSource credential) writer seeds reservePeer hmac before graph live handle application)
  let update (result : (RustM (Option (U64 × alloc.vec.Vec U8)) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) ×
      RegistrationNativePlatformBoundCompiler.PublicState P) :
      RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P :=
    (result.1.1, {before with
      front := result.1.2
      world := {before.world with world := (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world, result.2.1)}
      platform := result.2.2
      inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight})
  change simulateQ (seedEffects seeds)
    (update <$> ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf true) setup.source view failure allocation
      erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac before handle application).run
        before.front).run (before.world.world.2, before.platform)) =
    update <$> ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend (slotOf false) setup.source view failure allocation
      erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac before handle application).run
        before.front).run (before.world.world.2, before.platform)
  rw [simulateQ_map]
  exact congrArg (fun distribution => update <$> distribution) front

end Build
/-- Zero hidden-install footprints for both roles make the original free source program seed-neutral. The actual callbacks supply these local footprint facts internally. -/
theorem hidden_free_seed {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n A)
    (server : work.IsQueryBoundP (HiddenEnv .server) 0)
    (beacon : work.IsQueryBoundP (HiddenEnv .beacon) 0) :
    simulateQ (seedEffects seeds) work = work := by
  have serverScope : work.AllQueriesSatisfy (fun query => ¬HiddenEnv .server query) :=
    (OracleComp.isQueryBoundP_zero_iff work _).mp (by simpa only [not_not] using server)
  have beaconScope : work.AllQueriesSatisfy (fun query => ¬HiddenEnv .beacon query) :=
    (OracleComp.isQueryBoundP_zero_iff work _).mp (by simpa only [not_not] using beacon)
  clear server beacon
  induction work using OracleComp.inductionOn with
  | pure reply => rfl
  | query_bind query next ih =>
    obtain ⟨serverHead, serverTail⟩ := serverScope
    obtain ⟨beaconHead, beaconTail⟩ := beaconScope
    have head : seedEffects seeds query = (EnvEffects n).query query := by
      rcases query with coin | capability
      · rfl
      · cases capability <;> try rfl
        case installServer keyId binding reference =>
          cases reference with
          | known kernel => rfl
          | hidden slot => exact False.elim (serverHead rfl)
        case installBeacon owner shell reference =>
          cases reference with
          | known kernel => rfl
          | hidden slot => exact False.elim (beaconHead rfl)
    simp only [simulateQ_bind, simulateQ_spec_query, head]
    exact bind_congr fun reply => ih reply (serverTail reply) (beaconTail reply)

/-- Original fixed receive is seed-neutral even at a full-table overflow. Its complete concrete fallback sample and remembered result are retained. -/
theorem fixed_receive_seed (outputs : RegistrationNativeG3FirstTouch.Table n)
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    simulateQ (seedEffects seeds) ((entryReceiveFixed outputs source hmac query).run (before, allocator)) =
      (entryReceiveFixed outputs source hmac query).run (before, allocator) := by
  rw [entry_receive_fixed_body]
  split
  · split
    · rfl
    · rw [simulateQ_map, coins_seed_neutral]
  · rfl

section Quiet
variable {E I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every actual quiet callback is seed-neutral. Its internally proved zero hidden-install footprint covers Create, Bundle, records and refusals rather than imposing a caller scope condition. -/
theorem quiet_source_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (free : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query)
    (before : State n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks representation created
        selected pairs publicKey challenge writer query free).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet setup checks representation created
        selected pairs publicKey challenge writer query free).run before :=
  hidden_free_seed seeds _
    (QuietFootprint.quiet_hidden_attempt_free .server setup checks representation created selected pairs publicKey challenge writer query free before)
    (QuietFootprint.quiet_hidden_attempt_free .beacon setup checks representation created selected pairs publicKey challenge writer query free before)

end Quiet
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_known_branch_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_known_branch_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_known_branch_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_publication_effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_assigned_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_assigned_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_assigned_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_callback_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_assigned_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_assigned_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_assigned_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_frontend_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_assigned_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_assigned_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.world_build_assigned_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_frontend_assigned_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_free_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_free_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_free_seed excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_receive_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_receive_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixed_receive_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_receive_fixed_body]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.quiet_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.QuietFootprint.quiet_hidden_attempt_free]
