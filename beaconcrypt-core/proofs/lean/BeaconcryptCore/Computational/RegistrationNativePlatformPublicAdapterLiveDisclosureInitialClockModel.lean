-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
/-! The exact pre-dispatch source clock is private and executes before the actual source Build. Its maintained full-tape Carrier model retains read chronology, private initial snapshots, and all actual current-stream lineage positions in the same adaptive run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

abbrev ReadState := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.State (n := n) configuration created credential
abbrev State := ReadState (n := n) configuration created credential ×
  Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

noncomputable def physical (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Platform
        (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) :=
  let stored := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.physical configuration created credential before.1
  { stored with backend := (stored.backend.1, stored.backend.2, before.2) }

noncomputable def nextClock (query : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.next
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.initialPrivate
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.apiHistory
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sourcePrefix
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.attempt query)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.physical configuration created credential before.1).backend.2 before.2

noncomputable def handler (bit : Bool) : QueryImpl (Spec (source := source) (KemSK := KemSK))
    (StateT (State (n := n) configuration created credential) ProbComp) :=
  fun query before => (fun result => (result.1, result.2, nextClock configuration created credential query before)) <$>
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler configuration created credential bit query).run before.1

/-- The timing annotation and the maintained Carrier describe the exact same literal source query. -/
theorem query (bit : Bool) (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (handler configuration created credential bit selected).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration created bit selected)
        (physical configuration created credential before) := by
  simp only [handler, StateT.run, Functor.map_map]
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.interpreter,
    RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.mark_run, pure_bind]
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterTraceLift.run_lift]
  have associated := congrArg (fun computation =>
    (fun result => (result.1, result.2.1, result.2.2, nextClock configuration created credential selected before)) <$> computation)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.query configuration created credential bit selected before.1)
  simp only [Functor.map_map] at associated
  convert associated using 1 <;> rfl

/-- Every adaptive combined client executes with the exact initialized source clock semantics and complete source tape. -/
theorem program (bit : Bool) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (handler configuration created credential bit) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration created bit) work)
        (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program (handler configuration created credential bit)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.interpreter configuration created bit)
    (physical configuration created credential) (query configuration created credential bit) work before

/-- Dropping only the dispatch clock retains the actual adaptive read model and its entire initial-payload private trace. -/
theorem erase (bit : Bool) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential bit) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler configuration created credential bit) work).run before.1 := by
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro selected current
  simp only [handler, StateT.run, Functor.map_map, Prod.map, id_eq]
  exact id_map _

/-- Private source clocks do not weaken the same-run source-root coverage and complete material positions. -/
theorem recorded (bit : Bool) (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential)
    (result : A × State (n := n) configuration created credential)
    (seed : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.Invariant configuration created credential seed before.1.1.1)
    (supported : result ∈ support ((simulateQ (handler configuration created credential bit) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRegistrationStep.Invariant configuration created credential seed result.2.1.1.1 := by
  have inherited : (result.1, result.2.1) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler configuration created credential bit) work).run before.1) := by
    rw [← erase configuration created credential bit work before, support_map]
    exact ⟨result, supported, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.recorded
    configuration created credential bit work before.1 (result.1, result.2.1) seed prior inherited

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.recorded
