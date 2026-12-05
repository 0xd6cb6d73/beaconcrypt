-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostWith
import BeaconcryptCore.Computational.RegistrationNativeG3AuditedInstall

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Issued-role counts are returned by a free World program. Completing the private seed table therefore transports the already derived actual source quota without a new client or execution premise. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec Role Slot)
variable {n : Nat} {ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private def freeCounts {I : Type} {spec : OracleSpec I} (hit : spec.Domain → Option Role) :
    QueryImpl spec (StateT AttemptCounts (OracleComp spec)) := fun query before =>
  (fun reply => (reply, fun role => before role + if hit query = some role then 1 else 0)) <$> spec.query query

/-- The free count decoration retains every original query and response. -/
def countWorld : QueryImpl (WorldSpec n) (StateT AttemptCounts (OracleComp (WorldSpec n))) :=
  freeCounts hiddenAttempt

private theorem state_map_apply {S X Y : Type} (observe : X → Y) (work : StateT S ProbComp X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := by
  change (work before >>= fun result => pure (observe result.1, result.2)) = _
  rw [bind_pure_comp]
  rfl

private theorem counter_projection {I S W X : Type} {spec : OracleSpec I}
    (hit : spec.Domain → Option Role) (world : QueryImpl spec (StateT W ProbComp))
    (monitored : QueryImpl spec (StateT S ProbComp)) (physical : S → W) (counts : S → AttemptCounts)
    (step : ∀ query before,
      (fun result => ((result.1, counts result.2), physical result.2)) <$> (monitored query).run before =
        (fun result => ((result.1, fun role => counts before role + if hit query = some role then 1 else 0), result.2)) <$>
          (world query).run (physical before)) (work : OracleComp spec X) (before : S) :
    (fun result => ((result.1, counts result.2), physical result.2)) <$> (simulateQ monitored work).run before =
      (simulateQ world ((simulateQ (freeCounts hit) work).run (counts before))).run (physical before) := by
  have projection := OracleComp.map_run_simulateQ_eq_of_query_map_eq monitored
    (world.mapStateTBase (freeCounts hit)).flattenStateT (fun state => (counts state, physical state))
    (fun query current => by
      rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
      simp only [freeCounts, StateT.run, simulateQ_map, simulateQ_spec_query]
      change (fun result => (result.1, (counts result.2, physical result.2))) <$> (monitored query).run current = _
      have mapped := congrArg (fun distribution =>
        (fun result : (spec.Range query × AttemptCounts) × W => (result.1.1, (result.1.2, result.2))) <$> distribution)
        (step query current)
      simpa only [Functor.map_map, Prod.map_def, id_eq, Function.comp_def, state_map_apply, StateT.run] using mapped)
    work before
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  rw [← projection]
  simp only [Functor.map_map, Prod.map_def, id_eq]

/-- Forgetting only the detector from the actual monitor is the same free count decoration interpreted by the unchanged physical World. -/
theorem attempts_count_projection
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A) (before : AttemptState n) :
    (fun result => ((result.1, result.2.counts), result.2.world)) <$>
        (simulateQ (attemptWorld setup codec route) work).run before =
      (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        ((simulateQ countWorld work).run before.counts)).run before.world := by
  apply counter_projection hiddenAttempt (CborRecordWorldSimulation.guarded setup codec route)
    (attemptWorld setup codec route) AttemptState.world AttemptState.counts
  intro query current
  simp only [attemptWorld, StateT.run, bind_pure_comp, Functor.map_map]
  rfl

private theorem law_support {X : Type} {left right : ProbComp X}
    (same : LazyOracleDiscard.LawEq left right) : support left = support right := by
  apply OracleComp.support_eq_of_evalDistEq
  intro event
  let : MeasurableSpace X := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, same.evalDist_eq]

/-- Completing one fixed private table preserves every possible client return and its issued-role counts in the completion mixture. The complete semantic World is retained through the established seed-accounting view. -/
theorem completed_count_support
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : PqxdhRecordLiftWorld.State n) (counts : AttemptCounts)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (result)
    (reached : result ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
      ((simulateQ countWorld work).run counts)).run
        (RegistrationNativeSeedDelayCore.lens.set before
          ⟨fun slot => some (OracleComp.completeTable (RegistrationNativeSeedDelayCore.lens.get before) seeds slot)⟩))) :
    ∃ actual ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        ((simulateQ countWorld work).run counts)).run before),
      actual.1 = result.1 ∧ RegistrationNativeSeedDelay.view actual.2 = RegistrationNativeSeedDelay.view result.2 := by
  have completion := RegistrationNativeG3SeedTableCompletion.uniform_program setup codec route
    ((simulateQ countWorld work).run counts) before
  have possible : (result.1, RegistrationNativeSeedDelay.view result.2) ∈ support
      (do let table ← $ᵗ (RegistrationNativeG3SeedTableCompletion.Table n)
          Prod.map id RegistrationNativeSeedDelay.view <$>
            (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
              ((simulateQ countWorld work).run counts)).run
                (RegistrationNativeSeedDelayCore.lens.set before
                  ⟨fun slot => some (OracleComp.completeTable (RegistrationNativeSeedDelayCore.lens.get before) table slot)⟩)) := by
    rw [mem_support_bind_iff]
    refine ⟨seeds, mem_support_uniformSample _, ?_⟩
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  rw [law_support completion, support_map] at possible
  obtain ⟨actual, called, same⟩ := possible
  change (actual.1, RegistrationNativeSeedDelay.view actual.2) =
    (result.1, RegistrationNativeSeedDelay.view result.2) at same
  exact ⟨actual, called, (Prod.mk.inj same).1, (Prod.mk.inj same).2⟩

/-- A quota derived for the original lazy World applies to every supported fixed-table hidden run. It is an internal forward transport through the completion law, with no global type/countability or client bound assumption. -/
theorem completed_attempt_bound
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : AttemptState n) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (bound : ∀ actual ∈ support ((simulateQ (attemptWorld setup codec route) work).run before),
      ∀ role, actual.2.counts role ≤ 1) (result)
    (reached : result ∈ support ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
      ((simulateQ countWorld work).run before.counts)).run
        (RegistrationNativeSeedDelayCore.lens.set before.world
          ⟨fun slot => some (OracleComp.completeTable (RegistrationNativeSeedDelayCore.lens.get before.world) seeds slot)⟩))) :
    ∀ role, result.1.2 role ≤ 1 := by
  obtain ⟨actual, called, same, _world⟩ := completed_count_support setup codec route work before.world before.counts seeds result reached
  rw [← attempts_count_projection setup codec route work before, support_map] at called
  obtain ⟨monitored, monitoredRun, equal⟩ := called
  intro role
  have counts := congrArg (fun pair => pair.2 role) same
  have observed := congrArg (fun pair => pair.1.2 role) equal
  exact counts ▸ observed ▸ bound monitored monitoredRun role

/-- The completion changes only the original World's private seed cache. Existing counters and the proof detector are retained verbatim. -/
def completedAttempts (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (before : AttemptState n) : AttemptState n :=
  {before with world := RegistrationNativeSeedDelayCore.lens.set before.world ⟨fun slot => some (OracleComp.completeTable (RegistrationNativeSeedDelayCore.lens.get before.world) seeds slot)⟩}

/-- The internally derived lazy-run quota transports forward to the same actual monitor started at any fixed completed seed table. -/
theorem completed_attempt_monitor_bound
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : AttemptState n) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (bound : ∀ actual ∈ support ((simulateQ (attemptWorld setup codec route) work).run before),
      ∀ role, actual.2.counts role ≤ 1) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route) work).run (completedAttempts seeds before))) :
    ∀ role, result.2.counts role ≤ 1 := by
  have counted : ((result.1, result.2.counts), result.2.world) ∈ support
      ((simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        ((simulateQ countWorld work).run before.counts)).run (completedAttempts seeds before).world) := by
    have projected : ((result.1, result.2.counts), result.2.world) ∈ support
        ((fun outcome => ((outcome.1, outcome.2.counts), outcome.2.world)) <$>
          (simulateQ (attemptWorld setup codec route) work).run (completedAttempts seeds before)) := by
      rw [support_map]
      exact ⟨result, reached, rfl⟩
    rw [attempts_count_projection setup codec route work (completedAttempts seeds before)] at projected
    exact projected
  exact completed_attempt_bound setup codec route work before seeds bound _ counted

/-- From the empty actual World, completing a fixed table leaves the used-role origin invariant unchanged. The lazy-run quota therefore rules out every repeated issued role also in this completed run. -/
theorem completed_attempt_no_repeat
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (bound : ∀ actual ∈ support ((simulateQ (attemptWorld setup codec route) work).run (initialAttempts n)),
      ∀ role, actual.2.counts role ≤ 1) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route) work).run
      (completedAttempts seeds (initialAttempts n)))) : result.2.violation = false := by
  have initialUsed : UsedCounts (completedAttempts seeds (initialAttempts n)).world
      (completedAttempts seeds (initialAttempts n)).counts := by
    intro slot role used
    change false = true at used
    cases used
  have initialBad : (completedAttempts seeds (initialAttempts n)).violation = true →
      ∃ role, 2 ≤ (completedAttempts seeds (initialAttempts n)).counts role := by
    intro bad
    cases bad
  have invariant := attempts_preserve_invariant setup codec route work
    (completedAttempts seeds (initialAttempts n)) initialUsed initialBad result reached
  have bounded := completed_attempt_monitor_bound setup codec route work (initialAttempts n) seeds bound result reached
  cases flagged : result.2.violation with
  | false => rfl
  | true =>
    obtain ⟨role, repeated⟩ := invariant.2 flagged
    have once := bounded role
    omega

/-- The assigned-table interpretation keeps the original hidden request as its input, materializes only its kernel, and records the same successful role use. No slot is recovered by comparing concrete kernels. -/
noncomputable def seededKnownWorld
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n) :
    QueryImpl (WorldSpec n) (StateT (PqxdhRecordLiftWorld.State n) ProbComp)
  | .inr (.inl (.inr (.installServer keyId binding (.hidden slot)))) => fun before =>
      RegistrationNativeG3AuditedInstall.audit .server slot <$>
        (PqxdhRecordLiftWorld.effects (.inr (.installServer keyId binding
          (.known (PqxdhRecordLiftWorld.kernel .server (seeds slot)))))).run before
  | .inr (.inl (.inr (.installBeacon owner shell (.hidden slot)))) => fun before =>
      RegistrationNativeG3AuditedInstall.audit .beacon slot <$>
        (PqxdhRecordLiftWorld.effects (.inr (.installBeacon owner shell
          (.known (PqxdhRecordLiftWorld.kernel .beacon (seeds slot)))))).run before
  | query => CborRecordWorldSimulation.guarded setup codec route query

/-- At the actual Server callback, the table materialization retains every failure/refusal and the complete used-role map. Only seed-cache accounting is projected away. -/
theorem seeded_known_server
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (slot : Slot n) (before : PqxdhRecordLiftWorld.State n)
    (cached : before.seeds.1 slot = some (seeds slot)) (unused : before.used slot .server = false) :
    Prod.map id RegistrationNativeG3AuditedInstall.view <$>
      (seededKnownWorld setup codec route seeds (.inr (.inl (.inr (.installServer keyId binding (.hidden slot)))))).run before =
      Prod.map id RegistrationNativeG3AuditedInstall.view <$>
        (CborRecordWorldSimulation.guarded setup codec route (.inr (.inl (.inr (.installServer keyId binding (.hidden slot)))))).run before := by
  simpa only [seededKnownWorld, StateT.run, Functor.map_map, Function.comp_def,
    CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler] using
    RegistrationNativeG3AuditedInstall.server_effect keyId binding slot (seeds slot) before cached unused

/-- The same literal counted World law holds at the actual Beacon callback, including missing/wrong-phase owner refusal. -/
theorem seeded_known_beacon
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (slot : Slot n) (before : PqxdhRecordLiftWorld.State n)
    (cached : before.seeds.1 slot = some (seeds slot)) (unused : before.used slot .beacon = false) :
    Prod.map id RegistrationNativeG3AuditedInstall.view <$>
      (seededKnownWorld setup codec route seeds (.inr (.inl (.inr (.installBeacon owner shell (.hidden slot)))))).run before =
      Prod.map id RegistrationNativeG3AuditedInstall.view <$>
        (CborRecordWorldSimulation.guarded setup codec route (.inr (.inl (.inr (.installBeacon owner shell (.hidden slot)))))).run before := by
  simpa only [seededKnownWorld, StateT.run, Functor.map_map, Function.comp_def,
    CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler] using
    RegistrationNativeG3AuditedInstall.beacon_effect owner shell slot (seeds slot) before cached unused

/-- The actual hidden request and its assigned-table known interpretation have the same complete seed-normalized callback law whenever the internally supplied freshness and cache facts hold. Ordinary queries remain literal. -/
theorem seeded_known_query
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n)
    (cached : ∀ slot, before.seeds.1 slot = some (seeds slot)) (fresh : FreshAttempt query before) :
    Prod.map id RegistrationNativeG3AuditedInstall.view <$> (seededKnownWorld setup codec route seeds query).run before =
      Prod.map id RegistrationNativeG3AuditedInstall.view <$>
        (CborRecordWorldSimulation.guarded setup codec route query).run before := by
  rcases query with created | (effect | record)
  · rfl
  · rcases effect with coin | request
    · rfl
    · cases request <;> try rfl
      case installServer keyId binding ref =>
        cases ref with
        | known kernel => rfl
        | hidden slot =>
          exact seeded_known_server setup codec route seeds keyId binding slot before
            (cached slot) (fresh_attempt_server before keyId binding slot fresh)
      case installBeacon owner shell ref =>
        cases ref with
        | known kernel => rfl
        | hidden slot =>
          exact seeded_known_beacon setup codec route seeds owner shell slot before
            (cached slot) (fresh_attempt_beacon before owner shell slot fresh)
  · rfl

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {R Error Value Out E P : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

private theorem decorated_attempt_quota
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf true) target)).run (initialAttempts n))) :
    ∀ role, result.2.counts role ≤ 1 := by
  have erased : (eraseOutcome result.1, result.2) ∈ support ((simulateQ (attemptWorld setup codec route)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith configuration bounds first second budget previous
        ensureInit identityIndex serverKeyId true target)).run (initialAttempts n)) := by
    rw [← ghostWorkWith_erase configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target,
      simulateQ_map, StateT.run_map, support_map]
    exact ⟨result, reached, rfl⟩
  exact work_hidden_attempt_bound configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route target _ erased

/-- Every fixed complete seed table retains the internally proved issued-role bound for the actual decorated hidden run, including startup, Prepared, post, all refusals and the original log. -/
theorem ghostWorkWith_completed_attempt_bound
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)))) :
    ∀ role, result.2.counts role ≤ 1 :=
  completed_attempt_monitor_bound setup codec route _ (initialAttempts n) seeds
    (decorated_attempt_quota configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route target)
    result reached

/-- Every issued hidden reference remains unused before its callback under every fixed seed table. This is derived from the actual supported complete run, not required from its client or observer. -/
theorem ghostWorkWith_completed_no_repeat
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (target : Fin budget.accept × Fin budget.capacity) (result)
    (reached : result ∈ support ((simulateQ (attemptWorld setup codec route)
      (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)))) :
    result.2.violation = false :=
  completed_attempt_no_repeat setup codec route _ seeds
    (decorated_attempt_quota configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route target)
    result reached

end Clients
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.countWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.countWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.countWorld includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.hiddenAttempt]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_count_projection includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attemptWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_count_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_count_support

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_count_support includes [BeaconcryptCore.Computational.RegistrationNativeG3SeedTableCompletion.uniform_program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_count_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completedAttempts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completedAttempts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completedAttempts includes [OracleComp.completeTable]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_monitor_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_monitor_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_monitor_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_no_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_no_repeat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.attempts_preserve_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seededKnownWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seededKnownWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seededKnownWorld includes [BeaconcryptCore.Computational.RegistrationNativeG3AuditedInstall.audit]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_server

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_server includes [BeaconcryptCore.Computational.RegistrationNativeG3AuditedInstall.server_effect]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_beacon

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_beacon includes [BeaconcryptCore.Computational.RegistrationNativeG3AuditedInstall.beacon_effect]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_query

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_server]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_attempt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_attempt_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_attempt_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.work_hidden_attempt_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_no_repeat

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_no_repeat includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.completed_attempt_no_repeat]
