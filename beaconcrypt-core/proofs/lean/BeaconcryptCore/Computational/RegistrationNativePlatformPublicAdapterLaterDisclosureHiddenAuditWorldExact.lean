-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditSeededWorld

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Exact adaptive comparison follows only the actually supported fresh path. There is no stopped game or until-bad loss. The source-derived no-repeat theorem supplies the local path condition internally. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec Role Slot)
variable {n : Nat} {ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private inductive FreshExecution {I X S : Type} {spec : OracleSpec I}
    (impl : QueryImpl spec (StateT S ProbComp)) (fresh : spec.Domain → S → Prop) : OracleComp spec X → S → Prop where
  | pure (value : X) (before : S) : FreshExecution impl fresh (pure value) before
  | query_bind (query : spec.Domain) (next : spec.Range query → OracleComp spec X) (before : S)
      (enabled : fresh query before)
      (after : ∀ result ∈ support ((impl query).run before), FreshExecution impl fresh (next result.1) result.2) :
      FreshExecution impl fresh (OracleComp.queryBind query next) before

private theorem exact_run_of_fresh {I X S : Type} {spec : OracleSpec I}
    (left right : QueryImpl spec (StateT S ProbComp)) (fresh : spec.Domain → S → Prop)
    (same : ∀ query before, fresh query before → (left query).run before = (right query).run before)
    (work : OracleComp spec X) (before : S) (path : FreshExecution right fresh work before) :
    (simulateQ left work).run before = (simulateQ right work).run before := by
  induction path with
  | pure value before => rfl
  | query_bind query next before enabled after ih =>
    change (simulateQ left ((spec.query query : OracleComp spec _) >>= next)).run before =
      (simulateQ right ((spec.query query : OracleComp spec _) >>= next)).run before
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [same query before enabled]
    apply bind_congr_of_forall_mem_support
    intro result reached
    exact ih result reached

private theorem monitor_flag_persists
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (before : AttemptState n) (flagged : before.violation = true) :
    ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before), result.2.violation = true := by
  classical
  apply simulateQ_run_preserves_inv_of_query (attemptWorld setup codec route) (fun state => state.violation = true) _ work before flagged
  intro query current held result reached
  simp only [attemptWorld, StateT.run, bind_pure_comp, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  change (current.violation || !decide (FreshAttempt query current.world)) = true
  simp only [held, Bool.true_or]

private theorem monitored_fresh_execution
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A) (before : AttemptState n)
    (allFresh : ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run before), result.2.violation = false) :
    FreshExecution (CborRecordWorldSimulation.guarded setup codec route) FreshAttempt work before.world := by
  classical
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => exact FreshExecution.pure value before.world
  | query_bind query next ih =>
    have everySuffix : ∀ actual ∈ support ((attemptWorld setup codec route query).run before),
        ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) (next actual.1)).run actual.2), result.2.violation = false := by
      intro actual called result later
      apply allFresh result
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
      exact ⟨actual, called, later⟩
    have enabled : FreshAttempt query before.world := by
      obtain ⟨first, called⟩ := OracleComp.support_nonempty ((attemptWorld setup codec route query).run before)
      obtain ⟨last, later⟩ := OracleComp.support_nonempty
        ((simulateQ (attemptWorld setup codec route) (next first.1)).run first.2)
      have firstFalse : first.2.violation = false := by
        cases flagged : first.2.violation with
        | false => rfl
        | true =>
          have finalTrue := monitor_flag_persists setup codec route (next first.1) first.2 flagged last later
          have finalFalse := everySuffix first called last later
          rw [finalTrue] at finalFalse
          cases finalFalse
      simp only [attemptWorld, StateT.run, bind_pure_comp, support_map] at called
      obtain ⟨actual, _, same⟩ := called
      have marker := congrArg (fun result => result.2.violation) same
      have noneNew : (before.violation || !decide (FreshAttempt query before.world)) = false := marker.trans firstFalse
      by_contra absent
      simp only [absent, decide_false, Bool.not_false, Bool.or_true, Bool.true_eq_false] at noneNew
    apply FreshExecution.query_bind query next before.world enabled
    intro actual called
    let marked : (WorldSpec n).Range query × AttemptState n :=
      (actual.1, ⟨actual.2, countAttempt query before.counts,
        before.violation || !decide (FreshAttempt query before.world)⟩)
    have markedCall : marked ∈ support ((attemptWorld setup codec route query).run before) := by
      simp only [attemptWorld, StateT.run, bind_pure_comp, support_map]
      exact ⟨actual, called, rfl⟩
    exact ih actual.1 marked.2 (everySuffix marked markedCall)

open RegistrationNativeSeedDelayAccounting (counts)

/-- The guarded record admission shell, like the underlying World handler, never reads logical seed lookup/draw totals. No uniform or native accounting is erased here. -/
theorem guarded_seed_counts
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id counts <$> (CborRecordWorldSimulation.guarded setup codec route query).run before =
      Prod.map id counts <$> (CborRecordWorldSimulation.guarded setup codec route query).run (counts before) := by
  have shell : CborRecordWorldCursor.worldShell (counts before) = CborRecordWorldCursor.worldShell before := rfl
  simp only [CborRecordWorldSimulation.guarded, StateT.run, shell]
  cases refused : CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
  | none =>
    exact RegistrationNativeSeedDelayAccounting.handler_counts setup codec route query before
  | some reply =>
    simp only [map_pure, Prod.map_def, id_eq, counts]

/-- Normalize only private seed accounting between actual callbacks. The original seed values, used markers, all concrete kernels and every other World coordinate remain in the state. -/
noncomputable def logicalWorld
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (WorldSpec n) (StateT (PqxdhRecordLiftWorld.State n) ProbComp) :=
  fun query before => Prod.map id counts <$>
    (CborRecordWorldSimulation.guarded setup codec route query).run (counts before)

/-- Full actual execution projects to the per-callback accounting normalization, keeping its complete client output and semantic World. -/
theorem logical_world_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id counts <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run before =
      (simulateQ (logicalWorld setup codec route) work).run (counts before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ counts _ work before
  intro query current
  simpa only [logicalWorld, StateT.run, counts] using guarded_seed_counts setup codec route query current

private theorem server_counts (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (slot : Slot n)
    (seed : PqxdhRecordLiftSeed.Seed) (before : PqxdhRecordLiftWorld.State n)
    (cached : before.seeds.1 slot = some seed) (unused : before.used slot .server = false) :
    (Prod.map id counts ∘ RegistrationNativeG3AuditedInstall.audit .server slot) <$>
      (PqxdhRecordLiftWorld.installServer keyId binding (.known (PqxdhRecordLiftWorld.kernel .server seed))).run before =
      Prod.map id counts <$> (PqxdhRecordLiftWorld.installServer keyId binding (.hidden slot)).run before := by
  cases found : before.server with
  | none => simp only [PqxdhRecordLiftWorld.installServer, StateT.run, found, map_pure]; rfl
  | some server =>
    simp only [PqxdhRecordLiftWorld.installServer, StateT.run, found, PqxdhRecordLiftWorld.Unused, unused, and_true]
    split
    · have resolved := PqxdhRecordLiftWorld.resolve_hit .server slot before seed cached
      simp only [StateT.run] at resolved
      rw [resolved]
      simp only [PqxdhRecordLiftWorld.resolve, pure_bind, map_pure, PqxdhRecordLiftWorld.markUsed,
        RegistrationNativeG3AuditedInstall.audit, Function.comp_def, Prod.map_def, id_eq, counts]
      rfl
    · simp only [map_pure]; rfl

private theorem beacon_counts (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (slot : Slot n)
    (seed : PqxdhRecordLiftSeed.Seed) (before : PqxdhRecordLiftWorld.State n)
    (cached : before.seeds.1 slot = some seed) (unused : before.used slot .beacon = false) :
    (Prod.map id counts ∘ RegistrationNativeG3AuditedInstall.audit .beacon slot) <$>
      (PqxdhRecordLiftWorld.installBeacon owner shell (.known (PqxdhRecordLiftWorld.kernel .beacon seed))).run before =
      Prod.map id counts <$> (PqxdhRecordLiftWorld.installBeacon owner shell (.hidden slot)).run before := by
  simp only [PqxdhRecordLiftWorld.installBeacon, StateT.run]
  by_cases ready : PqxdhRecordLiftWorld.BeaconReady before owner
  · simp only [PqxdhRecordLiftWorld.Unused, unused, ready, and_self, ite_true]
    have resolved := PqxdhRecordLiftWorld.resolve_hit .beacon slot before seed cached
    simp only [StateT.run] at resolved
    rw [resolved]
    simp only [PqxdhRecordLiftWorld.resolve, pure_bind, map_pure, PqxdhRecordLiftWorld.markUsed,
      RegistrationNativeG3AuditedInstall.audit, Function.comp_def, Prod.map_def, id_eq, counts]
    rfl
  · simp only [PqxdhRecordLiftWorld.Unused, unused, ready, false_and, ite_false, map_pure]
    rfl

/-- With its derived cache and freshness facts, the assigned-kernel callback agrees even with the FULL cached table retained. Only the two logical seed counters differ. -/
theorem seeded_known_counts
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n)
    (cached : ∀ slot, before.seeds.1 slot = some (seeds slot)) (fresh : FreshAttempt query before) :
    Prod.map id counts <$> (seededKnownWorld setup codec route seeds query).run before =
      Prod.map id counts <$> (CborRecordWorldSimulation.guarded setup codec route query).run before := by
  rcases query with created | (effect | record)
  · rfl
  · rcases effect with coin | request
    · rfl
    · cases request <;> try rfl
      case installServer keyId binding ref =>
        cases ref with
        | known kernel => rfl
        | hidden slot =>
          let charged := PqxdhRecordLiftWorld.chargeEffect (.inr (.installServer keyId binding (.hidden slot))) before
          have law := server_counts keyId binding slot (seeds slot) charged (cached slot)
            (fresh_attempt_server before keyId binding slot fresh)
          simpa only [seededKnownWorld, StateT.run, Functor.map_map, Function.comp_def,
            CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler,
            PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, charged,
            PqxdhRecordLiftWorld.chargeEffect, PqxdhRecordLiftInterface.effectKind] using law
      case installBeacon owner shell ref =>
        cases ref with
        | known kernel => rfl
        | hidden slot =>
          let charged := PqxdhRecordLiftWorld.chargeEffect (.inr (.installBeacon owner shell (.hidden slot))) before
          have law := beacon_counts owner shell slot (seeds slot) charged (cached slot)
            (fresh_attempt_beacon before owner shell slot fresh)
          simpa only [seededKnownWorld, StateT.run, Functor.map_map, Function.comp_def,
            CborRecordWorldSimulation.guarded, CborRecordWorldClient.refusal, PqxdhRecordLiftWorld.handler,
            PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, charged,
            PqxdhRecordLiftWorld.chargeEffect, PqxdhRecordLiftInterface.effectKind] using law
  · rfl

private theorem fresh_projection {I X S T : Type} {spec : OracleSpec I}
    (left : QueryImpl spec (StateT S ProbComp)) (right : QueryImpl spec (StateT T ProbComp))
    (proj : S → T) (fresh : spec.Domain → S → Prop) (nextFresh : spec.Domain → T → Prop)
    (step : ∀ query before, Prod.map id proj <$> (left query).run before = (right query).run (proj before))
    (enabled : ∀ query before, fresh query before → nextFresh query (proj before))
    (work : OracleComp spec X) (before : S) (path : FreshExecution left fresh work before) :
    FreshExecution right nextFresh work (proj before) := by
  induction path with
  | pure value before => exact FreshExecution.pure value (proj before)
  | query_bind query next before held after ih =>
    apply FreshExecution.query_bind query next (proj before) (enabled query before held)
    intro reached supported
    rw [← step query before, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact ih actual called

private theorem fresh_invariant {I X S : Type} {spec : OracleSpec I}
    (impl : QueryImpl spec (StateT S ProbComp)) (fresh : spec.Domain → S → Prop) (inv : S → Prop)
    (preserved : ∀ query before, inv before → ∀ result ∈ support ((impl query).run before), inv result.2)
    (work : OracleComp spec X) (before : S) (path : FreshExecution impl fresh work before) (held : inv before) :
    FreshExecution impl (fun query state => fresh query state ∧ inv state) work before := by
  induction path with
  | pure value before => exact FreshExecution.pure value before
  | query_bind query next before enabled after ih =>
    apply FreshExecution.query_bind query next before ⟨enabled, held⟩
    intro actual reached
    exact ih actual reached (preserved query before held actual reached)

/-- The assigned table remains in the actual World cache through every admitted or refused query. -/
theorem guarded_cached_table
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n)
    (cached : ∀ slot, before.seeds.1 slot = some (seeds slot)) (result)
    (reached : result ∈ support ((CborRecordWorldSimulation.guarded setup codec route query).run before)) :
    ∀ slot, result.2.seeds.1 slot = some (seeds slot) := by
  simp only [CborRecordWorldSimulation.guarded, StateT.run] at reached
  cases refused : CborRecordWorldClient.refusal query (CborRecordWorldCursor.worldShell before) with
  | none =>
    simp only [refused] at reached
    have persists := (PqxdhRecordLiftWorld.handler_persists setup codec route query before result reached).1
    intro slot
    exact persists (cached slot)
  | some reply =>
    simp only [refused, mem_support_pure_iff] at reached
    subst result
    exact cached

private theorem logical_cached_table
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n)
    (cached : ∀ slot, before.seeds.1 slot = some (seeds slot)) (result)
    (reached : result ∈ support ((logicalWorld setup codec route query).run before)) :
    ∀ slot, result.2.seeds.1 slot = some (seeds slot) := by
  simp only [logicalWorld, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact guarded_cached_table setup codec route seeds query (counts before) cached actual called

/-- Interpret the original hidden tag with its assigned concrete kernel and successful used marker, normalizing only logical cache accounting between callbacks. -/
noncomputable def logicalKnownWorld
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n) :
    QueryImpl (WorldSpec n) (StateT (PqxdhRecordLiftWorld.State n) ProbComp) := fun query before =>
  Prod.map id counts <$> (seededKnownWorld setup codec route seeds query).run (counts before)

/-- An actually fresh complete execution agrees EXACTLY with the assigned-kernel World interpretation. This is structural fresh-path induction, with no stopped game, bad branch or probability loss. -/
theorem assigned_world_exact
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (allFresh : ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run
      (completedAttempts seeds (initialAttempts n))), result.2.violation = false) :
    (simulateQ (logicalKnownWorld setup codec route seeds) work).run
        (counts (completedAttempts seeds (initialAttempts n)).world) =
      Prod.map id counts <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run
        (completedAttempts seeds (initialAttempts n)).world := by
  have path := monitored_fresh_execution setup codec route work (completedAttempts seeds (initialAttempts n)) allFresh
  have normalized := fresh_projection (CborRecordWorldSimulation.guarded setup codec route)
    (logicalWorld setup codec route) counts FreshAttempt FreshAttempt
    (fun query before => by
      simpa only [logicalWorld, StateT.run, counts] using guarded_seed_counts setup codec route query before)
    (fun _ _ held => held) work _ path
  have cached : ∀ slot, (counts (completedAttempts seeds (initialAttempts n)).world).seeds.1 slot = some (seeds slot) := by
    intro slot
    rfl
  have completePath := fresh_invariant (logicalWorld setup codec route) FreshAttempt
    (fun state => ∀ slot, state.seeds.1 slot = some (seeds slot))
    (fun query before held result reached => logical_cached_table setup codec route seeds query before held result reached)
    work _ normalized cached
  have same := exact_run_of_fresh (logicalKnownWorld setup codec route seeds) (logicalWorld setup codec route)
    (fun query state => FreshAttempt query state ∧ ∀ slot, state.seeds.1 slot = some (seeds slot))
    (fun query before held => by
      change Prod.map id counts <$> (seededKnownWorld setup codec route seeds query).run (counts before) =
        Prod.map id counts <$> (CborRecordWorldSimulation.guarded setup codec route query).run (counts before)
      exact seeded_known_counts setup codec route seeds query (counts before) held.2 held.1)
    work _ completePath
  exact same.trans (logical_world_source setup codec route work _).symm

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

/-- The actual decorated hidden client has the exact assigned-kernel World interpretation at every fixed full seed table. Its full original log and client output are retained; all freshness is supplied by the actual supported-run theorem. -/
theorem ghostWorkWith_assigned_world
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (target : Fin budget.accept × Fin budget.capacity) :
    (simulateQ (logicalKnownWorld setup codec route seeds)
      (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId (slotOf true) target)).run
          (counts (completedAttempts seeds (initialAttempts n)).world) =
      Prod.map id counts <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world := by
  apply assigned_world_exact setup codec route _ seeds
  intro result reached
  exact ghostWorkWith_completed_no_repeat configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route seeds target result reached

end Clients
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_seed_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_seed_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_seed_counts includes [BeaconcryptCore.Computational.RegistrationNativeSeedDelayAccounting.handler_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logicalWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logicalWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logicalWorld includes [BeaconcryptCore.Computational.CborRecordWorldSimulation.guarded]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logical_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logical_world_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logical_world_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_seed_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.installServer]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_cached_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_cached_table

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.guarded_cached_table includes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.handler_persists]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logicalKnownWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logicalKnownWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logicalKnownWorld includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seededKnownWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_world_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_world_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_world_exact includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_assigned_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_assigned_world

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_assigned_world includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_no_repeat]
