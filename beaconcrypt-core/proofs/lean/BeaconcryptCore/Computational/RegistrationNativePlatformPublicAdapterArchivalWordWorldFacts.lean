-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly
/-! All-reply World-only certificates are derived from the literal authentication/record/installation source AST. They permit the proof-directed Word compiler without adding a caller source or capability premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet OnlyWorld)
open RegistrationNativeBeaconFrontend (M Owner)
variable {n : Nat} {I KemSK Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem mapped (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) (function : Value → Next)
    (quiet : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    (function <$> work).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)) :=
  (isQueryBound_map_iff work function () _ _).2 quiet

/-- Source-pure replies issue no additional capability or private KEM query. -/
theorem pure_quiet (value : Value) : Quiet (pure value : M n KemSK source Auxiliary Value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

/-- Source sequencing retains the literal all-reply World-only property through every branch and mutable nested state. -/
theorem bind_quiet (work : M n KemSK source Auxiliary Value) (next : Value → M n KemSK source Auxiliary Next)
    (first : Quiet work) (later : ∀ value, Quiet (next value)) : Quiet (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

/-- Every actual World effect keeps its original query and every possible reply within the World interface. -/
theorem effect_quiet (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    Quiet (RegistrationNativeBeaconFrontend.effect query : M n KemSK source Auxiliary _) := by
  intro owners environment
  simp only [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
  apply mapped
  exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- Arbitrary adaptive source continuations stay World-only when each literal callback does. -/
theorem simulate_quiet {J : Type} (spec : OracleSpec J) (implementation : QueryImpl spec (M n KemSK source Auxiliary))
    (quiet : ∀ query, Quiet (implementation query)) (work : OracleComp spec Value) : Quiet (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_quiet value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_quiet _ _ (quiet query) ih

/-- The original actual sampler executes its same World coin calls and exposes no additional private KEM interface. -/
theorem sample_quiet (work : ProbComp Value) : Quiet (RegistrationNativeBeaconFrontend.sample work : M n KemSK source Auxiliary Value) :=
  simulate_quiet unifSpec _ (fun query => effect_quiet (.inl query)) work

/-- Reading the literal source owner state issues no oracle call. -/
theorem get_quiet : Quiet (get : M n KemSK source Auxiliary (RegistrationNativeBeaconFrontend.State source)) := by
  intro owners environment
  simp only [StateT.run_get, StateT.run_pure]
  trivial

/-- Literal owner-state updates preserve the exact source shape and add no oracle call. -/
theorem modify_quiet (change : RegistrationNativeBeaconFrontend.State source → RegistrationNativeBeaconFrontend.State source) :
    Quiet (modify change : M n KemSK source Auxiliary Unit) := by
  intro owners environment
  simp only [StateT.run_modify, StateT.run_pure]
  trivial

/-- The original mutable environment journal is a pure source update, with no private KEM capability. -/
theorem updateEnv_quiet (change : RegistrationWorldAgreementCompiler.EnvState Auxiliary → RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Quiet (RegistrationNativeBeaconFrontend.updateEnv change : M n KemSK source Auxiliary Unit) := by
  intro owners environment
  simp only [RegistrationNativeBeaconFrontend.updateEnv, StateT.run_lift, bind_pure_comp, StateT.run_map, StateT.run_modify, map_pure]
  trivial

/-- Mandatory actual response authentication retains its hash and verification behavior and can issue only its literal World hash call. -/
theorem authentication_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    Quiet (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup source query) := by
  cases query with
  | hash request =>
    apply bind_quiet _ _ (effect_quiet _)
    intro digest
    exact pure_quiet _
  | mldsa request | ed25519 request => exact pure_quiet _

/-- The actual first-record primitive retains its mutable record journal, hash, open/seal and writer sampler while using only World calls on every reply path. -/
theorem record_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    Quiet (RegistrationNativeBeaconFrontend.record (n := n) (mldsaSource := source) (Auxiliary := Auxiliary) setup wire query) := by
  rw [RegistrationNativeRecordJournal.record_eq]
  apply bind_quiet _ _ (updateEnv_quiet _)
  intro recorded
  cases query <;> first
    | exact bind_quiet _ _ (effect_quiet _) (fun _ => pure_quiet _)
    | exact sample_quiet _

/-- Actual abort keeps its real World owner transition and introduces no private KEM access. -/
theorem abort_quiet (owner : Owner source) :
    Quiet (RegistrationNativeBeaconFrontend.abort owner : M n KemSK source Auxiliary Unit) :=
  bind_quiet _ _ (effect_quiet _) (fun _ => pure_quiet _)

/-- The corrected assigned-ID installation preserves its actual install/abort behavior and owner phase update using only World calls. -/
theorem install_quiet (index : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    Quiet (RegistrationNativePlatformBeaconFinish.install index owner completed : M n KemSK source Auxiliary _) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  apply bind_quiet _ _ (effect_quiet _)
  intro installed
  split
  · exact bind_quiet _ _ (modify_quiet _) (fun _ => pure_quiet _)
  · exact bind_quiet _ _ (abort_quiet _) (fun _ => pure_quiet _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.get_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.get_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.modify_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.install_quiet
