-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector
/-! Private low-call boundary notes compose the root collector with the actual root-aware source AST. Notes have no native query, state effect or random draw; the public adversary still has only the unchanged Low interface. All source queries and complete physical poststates are retained under erasure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector (Trace enter)
variable {n : Nat} {I KemSK E S A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Native := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Low := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev Note := Low.Domain →ₒ Unit
abbrev Spec := Native (n := n) (source := source) (E := E) (KemSK := KemSK) + Note

def embed : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  fun query => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl query)

def erase : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
    (OracleComp (Native (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => (Native (n := n) (source := source) (E := E) (KemSK := KemSK)).query query
  | .inr _ => pure ()

noncomputable def compile (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl Low (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query => do
  (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr query)
  simulateQ embed (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query)

noncomputable def interpreter
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT (S × Trace S) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation query
  | .inr query => fun before => pure ((), before.1, enter query before.1 before.2)

/-- Trusted embedding followed by private-note erasure is the identical original root-aware source AST. -/
theorem embed_erase (work : OracleComp (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) A) :
    simulateQ erase (simulateQ embed work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, embed, erase, ih]

/-- Erasing the private boundary marker leaves the complete actual current low callback. -/
theorem query_real (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : Low.Domain) :
    simulateQ erase (compile (n := n) (source := source) (E := E) setup checks query) =
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query := by
  simp only [compile, simulateQ_bind, simulateQ_spec_query, erase, pure_bind]
  exact embed_erase _

/-- Complete adaptive low continuations erase to the same internally source-reified callbacks. -/
theorem program_real (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp Low A) :
    simulateQ erase (simulateQ (compile (n := n) (source := source) (E := E) setup checks) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, query_real, ih]

/-- Every source leaf has its unchanged literal reply and full physical poststate; private boundary notes perform no native operation. -/
theorem query_erase
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S × Trace S) :
    Prod.map id Prod.fst <$> ((interpreter implementation query).run before) =
      (simulateQ implementation (erase query)).run before.1 := by
  cases query with
  | inl query => simpa only [interpreter, erase, simulateQ_spec_query] using
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.query_erase implementation query before
  | inr query =>
    simp only [interpreter, erase, StateT.run, simulateQ_pure, map_pure]
    rfl

/-- Private boundary notes and root collection erase through arbitrary adaptive extended source programs. -/
theorem program_erase
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A) (before : S × Trace S) :
    Prod.map id Prod.fst <$> (simulateQ (interpreter implementation) work).run before =
      (simulateQ implementation (simulateQ erase work)).run before.1 := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun query current => by simpa only [QueryImpl.apply_compose] using query_erase implementation query current) work before

/-- The full compiled low client has exactly the original source behavior after removing only private dependency metadata. -/
theorem compiled_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp Low A) (before : S × Trace S) :
    Prod.map id Prod.fst <$> (simulateQ (interpreter implementation) (simulateQ (compile setup checks) work)).run before =
      (simulateQ implementation (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run before.1 := by
  rw [program_erase, program_real]


/-- Trusted native embedding has exactly the collector's same per-leaf interpretation. -/
theorem embed_source
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) A) :
    simulateQ (interpreter implementation) (simulateQ embed work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, embed, interpreter, ih]

/-- One compiled low callback is exactly the private collector's same source operation with its actual opening backend snapshot. -/
theorem query_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (implementation : QueryImpl (Native (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : Low.Domain) (before : S × Trace S) :
    (simulateQ (interpreter implementation) (compile setup checks query)).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks implementation query).run before := by
  simp only [compile, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  change (simulateQ (interpreter implementation) (simulateQ embed
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query))).run
      (before.1, enter query before.1 before.2) = _
  rw [embed_source]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.embed_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.embed_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.compiled_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.compiled_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.embed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.embed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source
