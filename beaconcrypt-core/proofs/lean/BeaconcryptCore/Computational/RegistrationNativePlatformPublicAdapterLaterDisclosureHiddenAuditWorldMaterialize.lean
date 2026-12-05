-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostPointWhole
import BeaconcryptCore.Computational.RegistrationNativeG3GuardedMaterializedWorldProgram

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! The assigned-known callback is the original tag interpreter without a repetition game. Remove its success-audit bookkeeping under the existing semantic World view, then compose the source-derived fresh-path equality. The complete arbitrary client return is retained. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec Role Slot)
open RegistrationNativeSeedDelayAccounting (counts)
open RegistrationNativeHiddenWorldInstall (view)
variable {n : Nat} {ι KemSK Reader Response A : Type} {base : OracleSpec ι}

private theorem audit_counts (role : Role) (slot : Slot n) (result : Bool × PqxdhRecordLiftWorld.State n) :
    Prod.map id counts (RegistrationNativeG3AuditedInstall.audit role slot result) =
      RegistrationNativeG3AuditedInstall.audit role slot (Prod.map id counts result) := by
  rcases result with ⟨reply, reached⟩
  cases reply <;> rfl

/-- The assigned-known interpretation is the existing materialized tag interpreter, including its exact successful-use update and all failed replies. This identity has no freshness or table-cache premise. -/
theorem seeded_known_materialized
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n) :
    seededKnownWorld setup codec route seeds =
      RegistrationNativeG3GuardedWorld.step setup codec route seeds true ∘ₛ RegistrationNativeG3Materialize.materialize := by
  funext query
  rcases query with created | (effect | record)
  · simp only [seededKnownWorld, QueryImpl.apply_compose, RegistrationNativeG3Materialize.materialize,
      simulateQ_spec_query, RegistrationNativeG3GuardedWorld.step]
  · rcases effect with coin | request
    · simp only [seededKnownWorld, QueryImpl.apply_compose, RegistrationNativeG3Materialize.materialize,
        simulateQ_spec_query, RegistrationNativeG3GuardedWorld.step]
    · cases request <;> simp only [seededKnownWorld, QueryImpl.apply_compose,
        RegistrationNativeG3Materialize.materialize, simulateQ_spec_query, RegistrationNativeG3GuardedWorld.step]
      all_goals rename_i ref
      all_goals cases ref <;> simp only [simulateQ_spec_query, RegistrationNativeG3GuardedWorld.step]
      all_goals rfl
  · simp only [seededKnownWorld, QueryImpl.apply_compose, RegistrationNativeG3Materialize.materialize,
      simulateQ_spec_query, RegistrationNativeG3GuardedWorld.step]

/-- Logical seed accounting is not read by the assigned-known interpreter. Both installation audit updates commute with that accounting projection. -/
theorem seeded_known_counts_input
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (query : (WorldSpec n).Domain) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id counts <$> (seededKnownWorld setup codec route seeds query).run before =
      Prod.map id counts <$> (seededKnownWorld setup codec route seeds query).run (counts before) := by
  rcases query with created | (effect | record)
  · exact guarded_seed_counts setup codec route (.inl created) before
  · rcases effect with coin | request
    · exact guarded_seed_counts setup codec route (.inr (.inl (.inl coin))) before
    · cases request <;> try exact guarded_seed_counts setup codec route _ before
      case installServer keyId binding ref =>
        cases ref with
        | known kernel => exact guarded_seed_counts setup codec route _ before
        | hidden slot =>
          have law := congrArg (fun work => RegistrationNativeG3AuditedInstall.audit .server slot <$> work)
            (RegistrationNativeSeedDelayAccounting.effects_counts
              (.inr (.installServer keyId binding (.known (PqxdhRecordLiftWorld.kernel .server (seeds slot))))) before)
          have commute : (fun result : Bool × PqxdhRecordLiftWorld.State n =>
              Prod.map id counts (RegistrationNativeG3AuditedInstall.audit .server slot result)) =
              fun result => RegistrationNativeG3AuditedInstall.audit .server slot (Prod.map id counts result) :=
            funext (audit_counts .server slot)
          simp only [seededKnownWorld, StateT.run, Functor.map_map] at law ⊢
          rw [commute]
          exact law
      case installBeacon owner shell ref =>
        cases ref with
        | known kernel => exact guarded_seed_counts setup codec route _ before
        | hidden slot =>
          have law := congrArg (fun work => RegistrationNativeG3AuditedInstall.audit .beacon slot <$> work)
            (RegistrationNativeSeedDelayAccounting.effects_counts
              (.inr (.installBeacon owner shell (.known (PqxdhRecordLiftWorld.kernel .beacon (seeds slot))))) before)
          have commute : (fun result : Bool × PqxdhRecordLiftWorld.State n =>
              Prod.map id counts (RegistrationNativeG3AuditedInstall.audit .beacon slot result)) =
              fun result => RegistrationNativeG3AuditedInstall.audit .beacon slot (Prod.map id counts result) :=
            funext (audit_counts .beacon slot)
          simp only [seededKnownWorld, StateT.run, Functor.map_map] at law ⊢
          rw [commute]
          exact law
  · exact guarded_seed_counts setup codec route (.inr (.inr record)) before

/-- The complete assigned-known program has the same logical-accounting normalization as the actual hidden World. Client outputs and its full audit-updated used map remain. -/
theorem logical_known_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id counts <$> (simulateQ (seededKnownWorld setup codec route seeds) work).run before =
      (simulateQ (logicalKnownWorld setup codec route seeds) work).run (counts before) := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ counts _ work before
  intro query current
  simpa only [logicalKnownWorld, StateT.run, counts] using seeded_known_counts_input setup codec route seeds query current

/-- Removing private seed/use bookkeeping from the assigned-known execution yields exactly the actual guarded interpretation with only hidden installation references replaced by their assigned concrete kernels. -/
theorem realized_world_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (work : OracleComp (WorldSpec n) A) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id view <$>
        (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds) work).run before =
      Prod.map id view <$> (simulateQ (seededKnownWorld setup codec route seeds) work).run before := by
  rw [seeded_known_materialized, QueryImpl.simulateQ_compose]
  exact RegistrationNativeG3GuardedMaterializedWorldProgram.program_project setup codec route seeds work before

private theorem view_counts (before : PqxdhRecordLiftWorld.State n) : view (counts before) = view before := rfl

/-- For an actually fresh execution, materializing the original hidden references gives EXACTLY the hidden World run under the semantic World view. This uses the source-derived all-fresh fact; no stopped game or probability loss occurs. -/
theorem materialized_world_exact
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (allFresh : ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run
      (completedAttempts seeds (initialAttempts n))), result.2.violation = false) :
    Prod.map id view <$>
        (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds) work).run
          (completedAttempts seeds (initialAttempts n)).world =
      Prod.map id view <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run
        (completedAttempts seeds (initialAttempts n)).world := by
  rw [realized_world_source]
  have normalized := congrArg (fun work => Prod.map id view <$> work)
    (logical_known_source setup codec route seeds work (completedAttempts seeds (initialAttempts n)).world)
  have equal := congrArg (fun work => Prod.map id view <$> work)
    (assigned_world_exact setup codec route work seeds allFresh)
  simp only [Functor.map_map, Prod.map_def, id_eq, view_counts] at normalized equal
  exact normalized.trans equal


/-- The complete arbitrary return value agrees as well; in particular this can retain every actual Ghost log note. Only the private reached World is dropped here. -/
theorem materialized_value_exact
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (WorldSpec n) A)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n)
    (allFresh : ∀ result ∈ support ((simulateQ (attemptWorld setup codec route) work).run
      (completedAttempts seeds (initialAttempts n))), result.2.violation = false) :
    Prod.fst <$>
        (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds) work).run
          (completedAttempts seeds (initialAttempts n)).world =
      Prod.fst <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route) work).run
        (completedAttempts seeds (initialAttempts n)).world := by
  have actual := congrArg (fun work => Prod.fst <$> work)
    (materialized_world_exact setup codec route work seeds allFresh)
  simpa only [Functor.map_map, Function.comp_def, Prod.map_def, id_eq] using actual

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

/-- The actual decorated hidden client has the same assigned-known materialized interpretation at every fixed full seed table, retaining its original full output/log and semantic World. The actual supported-run theorem supplies all freshness internally. -/
theorem ghostWorkWith_materialized_world
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (target : Fin budget.accept × Fin budget.capacity) :
    Prod.map id view <$>
      (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world =
      Prod.map id view <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world := by
  apply materialized_world_exact setup codec route _ seeds
  intro result reached
  exact ghostWorkWith_completed_no_repeat configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route seeds target result reached

/-- The materialization leaves the complete actual decorated hidden return law unchanged. There is no final source/freshness/execution hypothesis. This is not yet a comparison to the accepted known Ghost client. -/
theorem ghostWorkWith_materialized_value
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (target : Fin budget.accept × Fin budget.capacity) :
    Prod.fst <$>
      (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world =
      Prod.fst <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world := by
  have actual := congrArg (fun work => Prod.fst <$> work)
    (ghostWorkWith_materialized_world configuration bounds first second budget previous ensureInit
      identityIndex serverKeyId codec route seeds target)
  simpa only [Functor.map_map, Function.comp_def, Prod.map_def, id_eq] using actual

/-- In particular, the binding public-result/log/inFlight projection survives exact assigned-kernel materialization of the decorated hidden World run. Every actual early Finish note is retained. -/
theorem ghostWorkWith_decorated_materialized
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (seeds : RegistrationNativeG3SeedTableCompletion.Table n) (target : Fin budget.accept × Fin budget.capacity) :
    (decoratedPublic ∘ Prod.fst) <$>
      (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world =
      (decoratedPublic ∘ Prod.fst) <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world := by
  have actual := congrArg (fun work => decoratedPublic <$> work)
    (ghostWorkWith_materialized_value configuration bounds first second budget previous ensureInit
      identityIndex serverKeyId codec route seeds target)
  simpa only [Functor.map_map, Function.comp_def] using actual


/-- Sampling one complete assigned seed table and materializing the actual decorated hidden requests retains the original hidden law. The whole original outcome/log is the return value; no supported log is reconstructed. -/
theorem ghostWorkWith_materialized_law
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    LazyOracleDiscard.LawEq
      (do let seeds ← $ᵗ (RegistrationNativeG3SeedTableCompletion.Table n)
          Prod.fst <$>
            (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds)
              (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
                identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world)
      (Prod.fst <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (initialAttempts n).world) := by
  have completion := (RegistrationNativeG3SeedTableCompletion.uniform_program setup codec route
    (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
      identityIndex serverKeyId (slotOf true) target) (initialAttempts n).world).map Prod.fst
  simp only [map_bind, Functor.map_map, Prod.map_def, id_eq] at completion
  apply LazyOracleDiscard.LawEq.trans (LazyOracleDiscard.LawEq.of_eq ?_) completion
  apply bind_congr
  intro seeds
  exact ghostWorkWith_materialized_value configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route seeds target

/-- The same completed-table materialization law retains exactly the public result, actual log and final inFlight projection named by route1440. -/
theorem ghostWorkWith_decorated_materialized_law
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (target : Fin budget.accept × Fin budget.capacity) :
    LazyOracleDiscard.LawEq
      (do let seeds ← $ᵗ (RegistrationNativeG3SeedTableCompletion.Table n)
          (decoratedPublic ∘ Prod.fst) <$>
            (simulateQ (RegistrationNativeG3GuardedMaterializedWorld.source setup codec route seeds)
              (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
                identityIndex serverKeyId (slotOf true) target)).run (completedAttempts seeds (initialAttempts n)).world)
      ((decoratedPublic ∘ Prod.fst) <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
        (ghostWorkWith (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
          identityIndex serverKeyId (slotOf true) target)).run (initialAttempts n).world) := by
  have actual := (ghostWorkWith_materialized_law (n := n) configuration bounds first second budget previous ensureInit
    identityIndex serverKeyId codec route target).map decoratedPublic
  simpa only [map_bind, Functor.map_map, Function.comp_def] using actual

end Clients
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_materialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_materialized

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_materialized includes [BeaconcryptCore.Computational.RegistrationNativeG3Materialize.materialize]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts_input

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts_input includes [BeaconcryptCore.Computational.RegistrationNativeSeedDelayAccounting.effects_counts]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logical_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logical_known_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.logical_known_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.seeded_known_counts_input]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.realized_world_source includes [BeaconcryptCore.Computational.RegistrationNativeG3GuardedMaterializedWorldProgram.program_project]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_world_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_world_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_world_exact includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_world_exact]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_value_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_value_exact

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_value_exact includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.materialized_world_exact]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_world

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_world includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_completed_no_repeat]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_value

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_value includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_world]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_decorated_materialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_decorated_materialized

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_decorated_materialized includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_value]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_law includes [BeaconcryptCore.Computational.RegistrationNativeG3SeedTableCompletion.uniform_program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_decorated_materialized_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_decorated_materialized_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_decorated_materialized_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_materialized_law]
