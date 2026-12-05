-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditNoRepeatWorld

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Installation footprints of the actual free callbacks. Internal source quotas count only hidden requests; publication, ordinary coins and local bookkeeping remain fully interpreted and do not spend this quota. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec EnvEffects Role Slot)
variable {n : Nat}

/-- The selected role's hidden-install query in the restricted environment effect sum. -/
def HiddenEnv (role : Role) (query : (EnvEffects n).Domain) : Prop :=
  hiddenAttempt (.inr (.inl query)) = some role

instance (role : Role) : DecidablePred (HiddenEnv (n := n) role) := fun query =>
  inferInstanceAs (Decidable (hiddenAttempt (.inr (.inl query)) = some role))

/-- Embedding the actual restricted environment keeps its hidden-install count exactly; no private record request is introduced. -/
theorem effect_lift_attempt_bound {Value : Type} (role : Role) (work : OracleComp (EnvEffects n) Value) (limit : Nat)
    (bound : work.IsQueryBoundP (HiddenEnv role) limit) :
    (simulateQ PqxdhRecordLiftInterface.effectLift work).IsQueryBoundP
      (fun query => hiddenAttempt query = some role) limit := by
  apply RawCtxSourceOpen.simulate_bound _ (HiddenEnv role) _ work limit bound
  intro query
  simp only [PqxdhRecordLiftInterface.effectLift, isQueryBoundP_query_iff]
  change HiddenEnv role query → 0 < if HiddenEnv role query then 1 else 0
  intro hit
  simp only [hit, ite_true, Nat.zero_lt_one]

/-- Existing ProbComp coins remain original draws and emit no installation capability. -/
theorem coins_hidden_free {Value : Type} (role : Role) (work : ProbComp Value) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (n := n) work).IsQueryBoundP
      (HiddenEnv role) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0 (isQueryBoundP_false work 0)
  intro query
  simp [RegistrationWorldCoinCompiler.envCoin, HiddenEnv, hiddenAttempt, isQueryBoundP_query_iff]

/-- Every actual liftLocal callback is installation-free, regardless of provider outcome or optional failure. -/
theorem local_hidden_free {State Value : Type} (role : Role) (work : StateT State ProbComp Value) (before : State) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal (n := n) work).run before).IsQueryBoundP
      (HiddenEnv role) 0 := coins_hidden_free role (work.run before)

/-- Actual native insertion makes at most its single Server request; all preparation/failure/refusal branches retain their original responses. -/
theorem server_hidden_install_bound {Encoded : Type} (role : Role) (control : pqxdh.ServerState) (slot : Slot n)
    (published : registration.PublishedServerResponse Encoded) :
    (RegistrationHiddenInstall.install control slot published).IsQueryBoundP (HiddenEnv role)
      (if role = .server then 1 else 0) := by
  cases prepared : peer.begin_peer_insert control published with
  | fail error | div => simp only [RegistrationHiddenInstall.install, prepared]; trivial
  | ok result => cases result with
    | Err previous => simp only [RegistrationHiddenInstall.install, prepared]; trivial
    | Ok pending =>
      cases requested : pending.request with
      | fail error | div => simp only [RegistrationHiddenInstall.install, prepared]; trivial
      | ok keyId =>
        cases divided : pending.into_parts with
        | fail error | div => simp only [RegistrationHiddenInstall.install, prepared]; trivial
        | ok parts =>
          simp only [RegistrationHiddenInstall.install, prepared]
          change OracleComp.IsQueryBoundP (((EnvEffects n).query (.inr (.installServer keyId
            (PqxdhRecordLiftInterface.PeerBinding.ofSession parts.1.binding) (.hidden slot))) : OracleComp (EnvEffects n) Bool)
            >>= fun inserted => pure (parts.2.finish inserted)) (HiddenEnv role) (if role = .server then 1 else 0)
          cases role <;> simp [HiddenEnv, hiddenAttempt]

/-- Only a successful publication reaches that one-request insertion tree. -/
theorem server_hidden_after_bound {Encoded : Type} (role : Role) (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    (RegistrationHiddenInstall.after control slot published).IsQueryBoundP (HiddenEnv role)
      (if role = .server then 1 else 0) := by
  cases published with
  | fail error | div => trivial
  | ok result => cases result with
    | Err previous => trivial
    | Ok published => exact server_hidden_install_bound role control slot published

/-- The complete routed Beacon install makes one hidden Beacon request only when its internally computed slot is present; its refusal suffix merely advances the owner. -/
theorem beacon_install_attempt_bound {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
    (role : Role) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (completed : registration.CompletedBeacon) (slot : Option (Slot n))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept.Tail n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.runFrontend slot
      (RegistrationNativePlatformBeaconFinish.install index owner completed)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet index owner completed)).run before).IsQueryBoundP
      (HiddenEnv role) (if role = .beacon ∧ slot.isSome then 1 else 0) := by
  rw [beacon_install_world]
  cases role <;> cases slot <;>
    simp [HiddenEnv, hiddenAttempt, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reroute]

private theorem hidden_is_install (role : Role) (query : (EnvEffects n).Domain) (hit : HiddenEnv role query) :
    RegistrationNativeSecretWordAtomInstallCaps.InstallEnv role query := by
  rcases query with coin | capability
  · cases hit
  · cases capability <;> simp only [HiddenEnv, hiddenAttempt, reduceCtorEq] at hit
    case installServer keyId binding reference =>
      cases reference <;> simp only [reduceCtorEq] at hit
      simpa only [RegistrationNativeSecretWordAtomInstallCaps.InstallEnv, Option.some.injEq] using hit.symm
    case installBeacon owner shell reference =>
      cases reference <;> simp only [reduceCtorEq] at hit
      simpa only [RegistrationNativeSecretWordAtomInstallCaps.InstallEnv, Option.some.injEq] using hit.symm


private def HiddenEffect (role : Role) : (RegistrationNativePlatformEffectCompiler.Spec n).Domain → Prop
  | .inl query => HiddenEnv role query
  | .inr _ => False
private instance (role : Role) : DecidablePred (HiddenEffect (n := n) role) := fun query => by
  cases query <;> dsimp only [HiddenEffect] <;> infer_instance

private def HiddenWork (role : Role) : (RegistrationNativePlatformPairedServerCompiler.WorkSpec n).Domain → Prop
  | .inl _ => False
  | .inr query => HiddenEnv role query
private instance (role : Role) : DecidablePred (HiddenWork (n := n) role) := fun query => by
  cases query <;> dsimp only [HiddenWork] <;> infer_instance

private theorem forward_attempt_bound {Value : Type} (role : Role) (work : OracleComp (EnvEffects n) Value) (limit : Nat)
    (bound : work.IsQueryBoundP (HiddenEnv role) limit) :
    (simulateQ RegistrationNativePlatformPairedServerCompiler.forward work).IsQueryBoundP (HiddenWork role) limit := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ work limit bound
  intro query
  simp only [RegistrationNativePlatformPairedServerCompiler.forward, isQueryBoundP_query_iff, HiddenWork]
  intro hit
  simp only [hit, ite_true, Nat.zero_lt_one]

private theorem known_install_hidden_free {Encoded : Type} (role : Role) (control : pqxdh.ServerState)
    (published : registration.PublishedServerResponse Encoded) :
    (RegistrationNativePairedServerService.knownInstall (n := n) control published).IsQueryBoundP (HiddenEnv role) 0 := by
  cases prepared : peer.begin_peer_insert control published with
  | fail error | div => simp only [RegistrationNativePairedServerService.knownInstall, prepared]; trivial
  | ok result => cases result with
    | Err previous => simp only [RegistrationNativePairedServerService.knownInstall, prepared]; trivial
    | Ok pending =>
      cases requested : pending.request with
      | fail error | div => simp only [RegistrationNativePairedServerService.knownInstall, prepared]; trivial
      | ok keyId =>
        cases divided : pending.into_parts with
        | fail error | div => simp only [RegistrationNativePairedServerService.knownInstall, prepared]; trivial
        | ok parts =>
          simp only [RegistrationNativePairedServerService.knownInstall, prepared]
          change OracleComp.IsQueryBoundP (((EnvEffects n).query (.inr (.installServer keyId
            (PqxdhRecordLiftInterface.PeerBinding.ofSession parts.1.binding) (.known parts.1.ratchet))) :
              OracleComp (EnvEffects n) Bool) >>= fun inserted => pure (parts.2.finish inserted)) (HiddenEnv role) 0
          simp [HiddenEnv, hiddenAttempt]

private theorem known_after_hidden_free {Encoded : Type} (role : Role) (control : pqxdh.ServerState)
    (published : RustM (RegistrationWorldServerPublication.Result Encoded)) :
    (RegistrationNativePairedServerService.knownAfter (n := n) control published).IsQueryBoundP (HiddenEnv role) 0 := by
  cases published with
  | fail error | div => trivial
  | ok result => cases result with
    | Err previous => trivial
    | Ok published => exact known_install_hidden_free role control published

private theorem bind_zero_attempts {Index Value Result : Type} {spec : OracleSpec Index}
    {predicate : spec.Domain → Prop} [DecidablePred predicate] {limit : Nat}
    {work : OracleComp spec Value} {next : Value → OracleComp spec Result}
    (first : work.IsQueryBoundP predicate 0)
    (later : ∀ value ∈ support work, (next value).IsQueryBoundP predicate limit) :
    (work >>= next).IsQueryBoundP predicate limit := by
  simpa only [Nat.zero_add] using isQueryBoundP_bind (n := 0) (m := limit) first later

section Publication
open BeaconcryptCore.Refinement
variable {E Platform : Type} [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

/-- The actual public first-record/sign/encode compiler spends no hidden-install allowance. Its original allocation, hash, signing and writer effects are retained. -/
theorem publication_hidden_free (role : Role) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      ((RegistrationNativePlatformBoundCompiler.compile source view failure allocation erased helper sign writer
        initial output).run before)).IsQueryBoundP (HiddenEnv (n := n) role) 0 := by
  classical
  have allowedTree := RegistrationNativePlatformPairedPublicationFree.compile (n := n) source view failure allocation erased helper sign writer
    initial output before
  have bound := (isQueryBoundP_zero_iff _ RegistrationNativePlatformPairedPublicationFree.Allowed).2 allowedTree
  apply RawCtxSourceOpen.simulate_bound _ (fun query => ¬RegistrationNativePlatformPairedPublicationFree.Allowed query)
    _ _ 0 bound
  intro query
  cases query with
  | inl effect =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect, isQueryBoundP_query_iff]
    intro hit
    have disallowed : ¬RegistrationNativePlatformPairedPublicationFree.Allowed (.inl effect) := fun allowed =>
      allowed role (hidden_is_install role effect hit)
    simp [disallowed]
  | inr coin =>
    simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect, HiddenEnv, hiddenAttempt,
      isQueryBoundP_query_iff]


private theorem publication_effect_hidden_free (role : Role) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((RegistrationNativePlatformBoundCompiler.compile source view failure allocation erased helper sign writer
      initial output).run before).IsQueryBoundP (HiddenEffect (n := n) role) 0 := by
  classical
  have allowedTree := RegistrationNativePlatformPairedPublicationFree.compile (n := n) source view failure allocation erased
    helper sign writer initial output before
  have bound := (isQueryBoundP_zero_iff _ RegistrationNativePlatformPairedPublicationFree.Allowed).2 allowedTree
  apply IsQueryBoundP.of_imp _ bound
  intro query hit allowed
  cases query with
  | inl effect => exact allowed role (hidden_is_install role effect hit)
  | inr coin => exact hit

private theorem target_attempt_bound {Value : Type} (role : Role) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (output : PqxdhServerAuthKeySchedule.Output) (work : OracleComp (RegistrationNativePlatformPairedServerCompiler.WorkSpec n) Value)
    (limit : Nat) (bound : work.IsQueryBoundP (HiddenWork role) limit)
    (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer
        initial output) work).run before)).IsQueryBoundP (HiddenEnv role) limit := by
  have compiled : ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased
      helper sign writer initial output) work).run before).IsQueryBoundP (HiddenEffect role) limit := by
    apply bound.simulateQ_run_StateT_of_step (impl := RegistrationNativePlatformPairedServerCompiler.target source view failure
      allocation erased helper sign writer initial output) (q := HiddenEffect role) _ before
    intro query current
    cases query with
    | inl _ => exact publication_effect_hidden_free source view failure allocation erased helper sign writer role initial output current
    | inr effect =>
      simp only [RegistrationNativePlatformPairedServerCompiler.target, RegistrationNativePlatformEffectCompiler.effect,
        StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff, isQueryBoundP_query_iff, HiddenWork, HiddenEffect]
      intro hit
      simp only [hit, ite_true, Nat.zero_lt_one]
  apply RawCtxSourceOpen.simulate_bound _ (HiddenEffect role) _ _ limit compiled
  intro query
  cases query with
  | inl effect =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect,
      isQueryBoundP_query_iff, HiddenEffect]
    intro hit
    simp only [hit, ite_true, Nat.zero_lt_one]
  | inr coin =>
    simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect, HiddenEnv, hiddenAttempt,
      HiddenEffect, isQueryBoundP_query_iff]

/-- The actual compiled Server branch attempts one hidden Server installation exactly in its hidden choice, and no hidden request in its known choice. Actual platform and native failure branches remain in the free program. -/
theorem server_branch_attempt_bound (role : Role) (control : pqxdh.ServerState)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (output : PqxdhServerAuthKeySchedule.Output)
    (slot : Option (Slot n)) (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.collapse
      (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
        control initial (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.choiceOf slot output))).run before).IsQueryBoundP
      (HiddenEnv role) (if role = .server ∧ slot.isSome then 1 else 0) := by
  cases slot with
  | none =>
    change (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer
        initial output) (RegistrationNativePlatformPairedServerCompiler.known control)).run before)).IsQueryBoundP (HiddenEnv role) _
    apply target_attempt_bound source view failure allocation erased helper sign writer role initial output _ _ _ before
    simp only [Option.isSome_none, Bool.false_eq_true, and_false, ite_false]
    unfold RegistrationNativePlatformPairedServerCompiler.known
    apply bind_zero_attempts
    · simp [HiddenWork]
    · intro published _
      exact forward_attempt_bound role _ 0 (known_after_hidden_free role control published)
  | some selected =>
    change (simulateQ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.effect
      ((simulateQ (RegistrationNativePlatformPairedServerCompiler.target source view failure allocation erased helper sign writer
        initial (PqxdhDeploymentHiddenLayout.joinOutput (PqxdhDeploymentHiddenLayout.splitOutput output).1
          RegistrationBoundPublication.fixedSeed)) (RegistrationNativePlatformPairedServerCompiler.hidden control selected)).run before)).IsQueryBoundP (HiddenEnv role) _
    apply target_attempt_bound source view failure allocation erased helper sign writer role initial _ _ _ _ before
    simp only [Option.isSome_some, and_true]
    unfold RegistrationNativePlatformPairedServerCompiler.hidden
    apply bind_zero_attempts
    · simp [HiddenWork]
    · intro published _
      exact forward_attempt_bound role _ _ (server_hidden_after_bound role control selected published)


/-- The actual memo lookup and compiled service spend at most the allowance of its internally chosen slot. Missing entries retain their original error response and spend none. -/
theorem server_service_attempt_bound {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK Platform →
      RegistrationNativeSecretWord.Key → Option (Slot n))
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK Platform)
    (role : Role) (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service hide source view failure allocation erased
      helper sign writer hmac entry control reference initial).run before).IsQueryBoundP (HiddenEnv role)
        (if role = .server ∧ (hide entry reference).isSome then 1 else 0) := by
  cases found : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup source hmac entry.entries reference with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, found, StateT.run_pure]
    trivial
  | some output =>
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service, found]
    exact server_branch_attempt_bound source view failure allocation erased helper sign writer role control initial output
      (hide entry reference) before

/-- A literal KEM reference in the actual hidden-mode service emits no hidden installation of either role. Overflow atom references are also covered by the preceding slot-specific zero case. -/
theorem server_service_literal_free {mlSource : RegistrationNativeMldsa.Source} {KemSK : Type}
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (entry : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK Platform)
    (role : Role) (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (literal : ∃ value, reference.word = .literal value)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : RegistrationNativePlatformBoundCompiler.PublicState Platform) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) source view failure allocation erased
      helper sign writer hmac entry control reference initial).run before).IsQueryBoundP (HiddenEnv role) 0 := by
  obtain ⟨value, word⟩ := literal
  have bound := server_service_attempt_bound source view failure allocation erased helper sign writer
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) hmac entry role control reference initial before
  simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf, word,
    Option.isSome_none, Bool.false_eq_true, and_false, ite_false] using bound

end Publication
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effect_lift_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effect_lift_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.effect_lift_attempt_bound includes [BeaconcryptCore.Computational.PqxdhRecordLiftInterface.effectLift]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.coins_hidden_free excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.local_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.local_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.local_hidden_free excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_install_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_install_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_install_bound excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_after_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_after_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_after_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_hidden_install_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.publication_hidden_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.publication_hidden_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.publication_hidden_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPairedPublicationFree.compile]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPairedPublicationFree.compile]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.HiddenEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.HiddenEnv

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.HiddenEnv excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_branch_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_literal_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_literal_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_literal_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.server_service_attempt_bound]
