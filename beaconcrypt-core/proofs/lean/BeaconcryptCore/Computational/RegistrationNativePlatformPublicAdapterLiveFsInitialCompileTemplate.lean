-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileGhostStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
/-! The initial stopped client is the literal observed indexed template consumed by the existing live KEM and root hybrids. It carries its actual private dispatch and computes its own original F39 event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "Template" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

private noncomputable instance predicateDecidable {Q : Type} (predicate : Q → Prop) : DecidablePred predicate :=
  fun _ => Classical.propDecidable _

/-- The exact initial source client and its full original target decision run inside the observed indexed template. -/
noncomputable def liveTemplate (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) : OracleComp Template Bool := do
  let result ← (simulateQ (clientHandler created credential (stopPolicy created credential target) (some target.2.val) bit) work).run ClientState.initial
  pure (clientDecision crypto canonical budget target winning guess bit result.1 result.2)

/-- The initial observed indexed template is compiled at the same selected parsed-accept coordinate as the live root hybrids. -/
noncomputable def liveProgram {Index : Type} {base : OracleSpec Index}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) :
    OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RoutedSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks target.1.val)
    (liveTemplate setup.source budget target winning guess bit created credential work)

/-- Each initial callback refuses the selected KEM reveal before service dispatch, for every possible service reply. -/
theorem client_query_quiet (selected : Nat)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (bit : Bool) (query : (Combined).Domain) (before : ClientState n source KemSK) :
    ((clientHandler created credential policy (some selected) bit query).run before).IsQueryBoundP
      (fun query => query = .inr selected) 0 := by
  cases query with
  | inl query => cases query with
    | inl ordinary =>
      simpa only [clientHandler, clientOrdinary, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
        RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.low_quiet selected none (.inl ordinary) before.lower
    | inr challenge => cases challenge with
      | build session left right =>
        simp only [clientHandler, clientChallenge, StateT.run]
        split
        · simp [clientSelectedBuild, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
            bind_pure_comp, isQueryBoundP_query_bind_iff]
        · exact isQueryBoundP_pure _ _ _
  | inr request =>
    simpa only [clientHandler, clientRead, StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterLiveFsClientStopRuleQueries.read_quiet selected created credential
        (fun _ opening asked => policy before.transcript opening asked) request before.lower

/-- Every adaptive initial program is quiet for its refused KEM handle without a source-run restriction. -/
theorem client_selected_quiet (selected : Nat)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (policy : Policy n source) (bit : Bool) (work : OracleComp Combined Value) (before : ClientState n source KemSK) :
    ((simulateQ (clientHandler created credential policy (some selected) bit) work).run before).IsQueryBoundP
      (fun query => query = .inr selected) 0 :=
  (isQueryBoundP_false work 0).simulateQ_run_of_step (fun _ impossible => False.elim impossible)
    (fun query _ state => client_query_quiet selected created credential policy bit query state) before

/-- The exact initial template supplied to the live hybrids never queries the selected reveal. -/
theorem template_selected_quiet (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) :
    (liveTemplate (n := n) crypto budget target winning guess bit created credential work).IsQueryBoundP
      (fun query => query = .inr target.2.val) 0 := by
  simpa only [liveTemplate, bind_pure_comp, isQueryBoundP_map_iff] using
    client_selected_quiet target.2.val created credential (stopPolicy created credential target) bit work ClientState.initial

/-- The literal compiled program has the required selected-handle zero reveal certificate. -/
theorem program_selected_quiet {Index : Type} {base : OracleSpec Index}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (budget : PqxdhDeploymentInterface.Budget) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (work : OracleComp Combined Value) :
    (liveProgram (n := n) (E := E) setup checks budget target winning guess bit created credential work).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) target.2.val) 0 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected
  apply IsQueryBoundP.of_imp (p' := fun query => query = .inr target.2.val)
  · intro query counted
    cases query with
    | inl other => exact False.elim counted
    | inr handle => exact congrArg Sum.inr counted
  · exact template_selected_quiet setup.source budget target winning guess bit created credential work

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_query_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_query_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_selected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.client_selected_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.template_selected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.template_selected_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.program_selected_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.program_selected_quiet

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientHandler,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientDecision,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.stopPolicy]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.liveTemplate excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.witness,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.physical,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.view]
