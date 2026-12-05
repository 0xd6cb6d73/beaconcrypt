-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntrySeeds
import BeaconcryptCore.Computational.RegistrationNativePlatformBoundCompilerSeed

/-! The actual Server and Beacon kernel sites retain the same first-record material while changing only their installation kernels or references. These source laws preserve failures and refusals, and actual traced slot presence persists through every supported suffix. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
variable {n : Nat}

/-- The internal known interpretation of a slot reference uses precisely that slot's assigned seed; all other effects remain the original queries. -/
noncomputable def seedEffects (seeds : Slot n → PqxdhRecordLiftSeed.Seed) :
    QueryImpl (EnvEffects n) (OracleComp (EnvEffects n))
  | .inr (.installServer keyId binding (.hidden slot)) =>
      (EnvEffects n).query (.inr (.installServer keyId binding
        (.known (PqxdhRecordLiftWorld.kernel .server (seeds slot)))))
  | .inr (.installBeacon owner shell (.hidden slot)) =>
      (EnvEffects n).query (.inr (.installBeacon owner shell
        (.known (PqxdhRecordLiftWorld.kernel .beacon (seeds slot)))))
  | query => (EnvEffects n).query query

/-- The original actual Beacon opening changes only its retained completed kernel at fixed material44. Initial/ratchet charges and every primitive request remain in the same frontend. -/
theorem beacon_opening_seed {ι KemSK : Type} {mlSource : RegistrationNativeMldsa.Source} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
        (n := n) (mlSource := mlSource) setup wire agreed (PqxdhDeploymentHiddenLayout.joinOutput material seed) =
      RegistrationBeaconSeed.replace (PqxdhRecordLiftWorld.kernel .beacon seed) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
          (n := n) (mlSource := mlSource) setup wire agreed
          (PqxdhDeploymentHiddenLayout.joinOutput material RegistrationBeaconSeed.fixedSeed) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
  rw [RegistrationBeaconSeed.program_split]
  simp only [simulateQ_map, map_bind]
  apply bind_congr
  intro _
  by_cases valid : RawCtxReceive.ValidFrame agreed.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes agreed.binding.associated_data) (RegistrationBeaconBoundSource.frame agreed)
  · simp only [valid, ite_true, map_bind, RegistrationBeaconSeed.publicProgram]
  · simp only [valid, ite_false, RegistrationBeaconSeed.publicProgram]

/-- Materializing a hidden Server installation uses exactly the completed actual private kernel and the same public binding, allocation gate, reply and finish. -/
theorem server_install_seed {Encoded : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (control : pqxdh.ServerState) (slot : Slot n) (published : registration.PublishedServerResponse Encoded) :
    simulateQ (seedEffects seeds) (RegistrationHiddenInstall.install control slot published) =
      RegistrationNativePairedServerService.knownInstall control
        (RegistrationPublicationKernelErasure.published (PqxdhRecordLiftWorld.kernel .server (seeds slot)) published) := by
  obtain ⟨next, nextRun⟩ := BeaconcryptCore.PanicFreedom.server_next_key_id_ok control
  cases next
  all_goals simp only [RegistrationHiddenInstall.install, RegistrationNativePairedServerService.knownInstall,
    peer.begin_peer_insert, nextRun, RegistrationPublicationKernelErasure.published,
    registration.PublishedServerResponse.into_parts, pqxdh.ServerState.impl.last_key_id,
    peer.Peer.from_trusted_parts, bind_tc_ok]
  all_goals dsimp! only
  all_goals try split
  all_goals rfl

/-- The same installation correspondence keeps every original enclosing publication failure, refusal and divergence. -/
theorem server_after_seed {Encoded : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    simulateQ (seedEffects seeds) (RegistrationHiddenInstall.after control slot published) =
      RegistrationNativePairedServerService.knownAfter control
        (RegistrationPublicationKernelErasure.result (PqxdhRecordLiftWorld.kernel .server (seeds slot)) published) := by
  cases published with
  | fail error => rfl
  | div => rfl
  | ok value => cases value with
    | Err previous => rfl
    | Ok value => exact server_install_seed seeds control slot value

/-- The actual Beacon installation has identical public continuation and owner-state updates when its routed hidden reference is materialized to the assigned kernel. Both refusal and success are retained. -/
theorem beacon_install_seed {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (completed : registration.CompletedBeacon)
    (slot : Slot n)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend (some slot)
        (RegistrationNativePlatformBeaconFinish.install index owner completed)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner completed)).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend none
        (RegistrationNativePlatformBeaconFinish.install index owner
          { completed with kernel := PqxdhRecordLiftWorld.kernel .beacon (seeds slot) })
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner _)).run before := by
  rw [beacon_install_world, beacon_install_world]
  simp only [simulateQ_bind, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute, seedEffects]
  apply bind_congr
  intro installed
  cases installed with
  | false =>
    simp only [Bool.false_eq_true, reduceIte, simulateQ_bind, simulateQ_spec_query, seedEffects, simulateQ_pure]
  | true =>
    simp only [reduceIte, simulateQ_pure]

private theorem quiet_seed_effects {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) A)
    (quiet : work.AllQueriesSatisfy RegistrationNativePlatformPairedPublicationFree.Allowed) :
    simulateQ (seedEffects seeds)
        (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect work) =
      simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    obtain ⟨allowed, tail⟩ := quiet
    simp only [simulateQ_bind, simulateQ_spec_query]
    have head : simulateQ (seedEffects seeds)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect query) =
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect query := by
      cases query with
      | inr coin => rfl
      | inl effect => cases effect with
        | inl coin => rfl
        | inr capability => cases capability with
          | installServer keyId binding reference => exact False.elim (allowed .server rfl)
          | installBeacon owner shell reference => exact False.elim (allowed .beacon rfl)
          | _ => rfl
    rw [head]
    exact bind_congr fun reply => ih reply (tail reply)

/-- Replaying any original query/reply can only add hidden-slot presence. It never removes an earlier successful installation witness, including on refusal or known-kernel queries. -/
theorem slot_update_presence (query : (PqxdhRecordLiftInterface.WorldSpec n).Domain)
    (reply : (PqxdhRecordLiftInterface.WorldSpec n).Range query)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n)) (handle : PqxdhDeploymentInterface.Handle)
    (present : (slots handle).isSome = true) :
    (slotUpdate query reply slots handle).isSome = true := by
  rcases query with created | (coin | capability) | record
  · exact present
  · exact present
  · cases capability <;> try exact present
    case installServer keyId binding reference =>
      cases reference with
      | known kernel => exact present
      | hidden slot => cases reply with
        | false => exact present
        | true =>
          change (if handle = .peer keyId then some slot else slots handle).isSome = true
          split
          · rfl
          · exact present
    case installBeacon owner shell reference =>
      cases reference with
      | known kernel => exact present
      | hidden slot => cases reply with
        | false => exact present
        | true =>
          change (if handle = .owner owner then some slot else slots handle).isSome = true
          split
          · rfl
          · exact present
  · exact present

/-- A successful traced installation remains present through every supported adaptive suffix, independently of the private World interpreter. -/
theorem slot_trace_persists {A : Type}
    (work : OracleComp (PqxdhRecordLiftInterface.WorldSpec n) A)
    (slots : PqxdhDeploymentInterface.Handle → Option (Slot n))
    (handle : PqxdhDeploymentInterface.Handle) (present : (slots handle).isSome = true)
    (result : A × (PqxdhDeploymentInterface.Handle → Option (Slot n)))
    (reached : result ∈ support ((slotTrace work).run slots)) :
    (result.2 handle).isSome = true := by
  induction work using OracleComp.inductionOn generalizing slots result with
  | pure value =>
    simp only [slotTrace, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact present
  | query_bind query next ih =>
    change result ∈ support (do
      let reply ← OracleComp.lift ((PqxdhRecordLiftInterface.WorldSpec n).query query)
      (slotTrace (next reply)).run (slotUpdate query reply slots)) at reached
    obtain ⟨reply, _, tail⟩ := OracleComp.mem_support_bind_peel _ _ reached
    exact ih reply (slotUpdate query reply slots) (slot_update_presence query reply slots handle present) result tail

section Server
open BeaconcryptCore.Refinement
variable {E Platform : Type} [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

/-- Seed materialization does not touch any actual first-record/hash/sign/writer prefix of the complete public publication compiler. Its no-install scope is derived internally. -/
theorem server_publication_effects (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    simulateQ (seedEffects seeds)
        (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
          ((RegistrationNativePlatformBoundCompiler.compile source view failure allocation erased helper sign writer
            initial output).run before)) =
      simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
        ((RegistrationNativePlatformBoundCompiler.compile source view failure allocation erased helper sign writer
          initial output).run before) :=
  quiet_seed_effects seeds _
    (RegistrationNativePlatformPairedPublicationFree.compile source view failure allocation erased helper sign writer initial output before)

private def envLift : QueryImpl (EnvEffects n) (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) :=
  fun query => (RegistrationNativePlatformEffectCompiler.Spec n).query (.inl query)

private theorem target_after_run {A : Type}
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (work : OracleComp (EnvEffects n) A) (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    (simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output)
      (simulateQ RegistrationNativePlatformPairedServerCompiler.forward work)).run before =
      (fun result => (result, before)) <$> simulateQ envLift work := by
  rw [← QueryImpl.simulateQ_compose]
  have same : RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer initial output ∘ₛ
      RegistrationNativePlatformPairedServerCompiler.forward =
      (envLift.liftTarget (StateT (RegistrationNativePlatformBoundCompiler.PublicState Platform)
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
    (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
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

/-- At the actual Server kernel site, interpreting its hidden slot by the assigned seed gives the literal original known branch. The first record, all publication effects, source failures and actual installation reply remain unchanged. -/
theorem server_branch_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (control : pqxdh.ServerState) (slot : Slot n) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (material : PqxdhDeploymentHiddenLayout.Material)
    (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.hidden ⟨slot, material⟩))).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
        (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
          control initial (.known (PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot))))).run before := by
  simp only [RegistrationNativePlatformServerRestrictedService.branch,
    RegistrationNativePlatformPairedServerCompiler.hidden, RegistrationNativePlatformPairedServerCompiler.known]
  rw [paired_stage_run, paired_stage_run]
  simp only [simulateQ_bind, simulateQ_pure]
  rw [server_publication_effects]
  rw [RegistrationNativePlatformBoundCompilerSeed.split source view failure allocation erased helper sign writer initial material (seeds slot),
    StateT.run_map, simulateQ_map, bind_map_left]
  apply bind_congr
  intro published
  rw [server_after_seed]

/-- The actual entry-fed Server callback has the same original known code under seed materialization. The local memo/slot invariant supplies its completed kernel internally at this callback boundary. -/
theorem server_callback_seed {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK Platform)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformBoundCompiler.PublicState Platform)
    (output : PqxdhServerAuthKeySchedule.Output) (slot : Slot n)
    (cached : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup source hmac
      entry.entries reference = some output)
    (received : reference ∈ entry.inFlight)
    (assigned : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true entry reference = some slot)
    (graph : EntrySeedsAgree seeds entry) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) source view failure allocation
        erased helper sign writer hmac entry control reference initial).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false) source view failure allocation
        erased helper sign writer hmac entry control reference initial).run before := by
  have atom : reference.word = .atom := by
    cases word : reference.word with
    | literal bytes => simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf,
        word, reduceCtorEq] at assigned
    | atom => rfl
  have actualSeed := graph reference received output
    (by simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup, atom] using cached)
    slot assigned
  have outputEq : PqxdhDeploymentHiddenLayout.joinOutput
      (PqxdhDeploymentHiddenLayout.splitOutput output).1 (seeds slot) = output := by
    rw [← actualSeed]
    exact PqxdhDeploymentHiddenLayout.join_split output
  have actual := server_branch_seed source view failure allocation erased helper sign writer seeds control slot initial
    (PqxdhDeploymentHiddenLayout.splitOutput output).1 before
  rw [outputEq] at actual
  have knownSlot : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf false entry reference = none := rfl
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service,
    cached, assigned, knownSlot, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf] using actual

/-- The actual hidden Server callback reads only an entry's public material. Its unused seed and other private entry-state coordinates cannot change any completion query, reply or public-state outcome. -/
theorem hidden_server_callback_material {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (first second : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK Platform)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : RegistrationNativePlatformBoundCompiler.PublicState Platform)
    (firstOutput secondOutput : PqxdhServerAuthKeySchedule.Output) (slot : Slot n)
    (firstCached : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup source hmac
      first.entries reference = some firstOutput)
    (secondCached : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup source hmac
      second.entries reference = some secondOutput)
    (firstSlot : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true first reference = some slot)
    (secondSlot : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true second reference = some slot)
    (sameMaterial : (PqxdhDeploymentHiddenLayout.splitOutput firstOutput).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput secondOutput).1) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) source view failure allocation
      erased helper sign writer hmac first control reference initial).run before =
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) source view failure allocation
      erased helper sign writer hmac second control reference initial).run before := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service,
    firstCached, secondCached, firstSlot, secondSlot,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf, sameMaterial]

end Server
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seedEffects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seedEffects

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seedEffects includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.kernel]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_seed includes [BeaconcryptCore.Computational.RegistrationBeaconSeed.program_split]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_seed excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_install_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_update_presence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_update_presence

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_update_presence excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_persists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_persists

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_trace_persists includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.slot_update_presence]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_publication_effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_publication_effects

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_publication_effects includes [BeaconcryptCore.Computational.RegistrationNativePlatformPairedPublicationFree.compile]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformBoundCompilerSeed.split,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_after_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_callback_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_callback_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_callback_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_callback_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_callback_material

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hidden_server_callback_material excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.handler]
