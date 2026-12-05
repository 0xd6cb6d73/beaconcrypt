-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint
/-! Per-callback challenge-channel footprint of the indexed KEM-first compiler. `ArchivalIndexedEarly.compile setup checks a` compiles each query of the indexed archival template (`ArchivalIndexedTemplate.Spec`: a Low callback annotated with its pre-call parsed-accept counter, a Native read, or an adaptive post query) and routes the KEM encapsulations of exposed queries to the challenge channel (`KemTargetRouting.Challenged`).

`compile_challenges` proves, on every reply path, that a compiled query reaches the challenge channel at most once, and only if it is a Low callback annotated with ordinal `a` whose native command is a Server accept (`WindowAccept`). Every other query, in particular every Beacon create, bundle and finish callback and every Native read and post query inside the window, has a zero bound. The ingredients are the typed-handler footprint `KemTargetRoutingFootprint.handler_encapsulations`, the raw adapter's per-command bound `RegistrationNativeRawAdapter.query_bound`, and the existing routing lemmas `KemTargetRouting.selection_unexposed` and `selection_exposed`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation (Encapsulates)
open RegistrationNativePlatformPublicAdapterKemTargetRouting (Challenged)
variable {n : Nat} {I KemSK E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Routed" => RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.RootAmbient (n := n) (source := source) (E := E)

/-- A Low callback whose native command is a Server accept (native command class 3). -/
def LowAccept (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Prop :=
  RegistrationNativeLedgerCaps.coreKind (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query) = 3

instance lowAcceptDecidable (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Decidable (LowAccept query) :=
  inferInstanceAs (Decidable (_ = _))

private theorem accept_kind (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept query ↔ RegistrationNativeRawAdapter.kind query = 3 := by
  rcases query with coin | command
  · simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept, RegistrationNativeRawAdapter.kind]
  · cases command <;> simp [RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept, RegistrationNativeRawAdapter.kind]

private theorem typed_step (setup : Setup base KemSK) (checks : Checks) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks
      RegistrationNativeConcreteCodec.wire query).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK))
      (if RegistrationNativeRawAdapter.kind query = 3 then 1 else 0) := by
  have step := RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.handler_encapsulations (n := n) (source := source) (E := E)
    (KemSK := KemSK) setup checks RegistrationNativeConcreteCodec.wire query
  by_cases hit : RegistrationNativePlatformPublicAdapterKemTargetRoutingFootprint.IsAccept query
  · simpa only [hit, (accept_kind query).1 hit, ite_true] using step
  · have other : ¬ RegistrationNativeRawAdapter.kind query = 3 := fun same => hit ((accept_kind query).2 same)
    simpa only [hit, other, ite_false] using step

private theorem raw_step (setup : Setup base KemSK) (checks : Checks) (selected : RegistrationNativeInterface.Spec.Domain) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E)
      setup checks RegistrationNativeConcreteCodec.wire) (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire selected)).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK))
      (if RegistrationNativeLedgerCaps.coreKind selected = 3 then 1 else 0) :=
  RawCtxSourceOpen.simulate_bound _ (fun query => RegistrationNativeRawAdapter.kind query = 3) _ _ _
    (RegistrationNativeRawAdapter.query_bound RegistrationNativeConcreteCodec.wire selected 3) (typed_step setup checks)

/-- Every actual archival Low callback (after parsing) issues at most one KEM encapsulation query, and none unless its native command is a Server accept. -/
theorem low_encapsulations (setup : Setup base KemSK) (checks : Checks) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks query).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) (if LowAccept query then 1 else 0) := by
  rcases query with query | query
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
      simulateQ_spec_query, LowAccept, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] using raw_step setup checks _
  · cases query <;> simpa only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query, LowAccept,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery] using raw_step setup checks _

private theorem exposed_step (query : (RootSpec).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) true query).IsQueryBoundP
      (Challenged (ambient := Routed) (KemSK := KemSK)) (if Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK) query then 1 else 0) := by
  rcases query with (query | (query | key)) | query <;>
    simp [RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.compile, RegistrationNativeKemRouting.route,
      isQueryBoundP_query_iff, Challenged, Encapsulates]

private theorem exposed_bound {Value : Type} (work : OracleComp (RootSpec) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) true) work).IsQueryBoundP
      (Challenged (ambient := Routed) (KemSK := KemSK)) cap :=
  RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded exposed_step

/-- A template query that the indexed compiler at `selectedAccept` may send to the challenge channel: a Low Server-accept callback annotated with ordinal `selectedAccept`. -/
def WindowAccept (selectedAccept : Nat) : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)).Domain → Prop
  | .inl (ordinal, query) => ordinal = selectedAccept ∧ LowAccept query
  | .inr _ => False

noncomputable instance windowAcceptDecidable (selectedAccept : Nat) :
    DecidablePred (WindowAccept (n := n) (source := source) selectedAccept) := Classical.decPred _

/-- Challenge-channel footprint of the indexed KEM-first compiler: each compiled template query reaches the challenge channel at most once, and only if it is the Server-accept Low callback annotated with the selected ordinal. -/
theorem compile_challenges (setup : Setup base KemSK) (checks : Checks) (selectedAccept : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (n := n) (source := source) (E := E) (KemSK := KemSK) setup checks
      selectedAccept query).IsQueryBoundP (Challenged (ambient := Routed) (KemSK := KemSK))
      (if WindowAccept selectedAccept query then 1 else 0) := by
  rcases query with ⟨ordinal, low⟩ | (getQuery | postQuery)
  · by_cases same : ordinal = selectedAccept
    · subst same
      rw [RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_exposed]
      apply exposed_bound
      simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
        RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterArchivalWordClient.actual, WindowAccept, true_and] using low_encapsulations setup checks low
    · simpa only [WindowAccept, same, false_and, ite_false] using
        RegistrationNativePlatformPublicAdapterKemTargetRouting.selection_unexposed setup checks selectedAccept ordinal low same
  · simp only [WindowAccept, ite_false]
    apply exposed_bound
    simp [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.actual,
      RegistrationNativePlatformPublicAdapterArchivalRootClient.get, RegistrationNativeKemServerInterface.get,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      isQueryBoundP_query_iff, Encapsulates]
  · simp only [WindowAccept, ite_false]
    apply exposed_bound
    rcases postQuery with coin | postQuery
    on_goal 2 => cases postQuery
    all_goals simp [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.actual,
      RegistrationNativePlatformPublicAdapterArchivalRootClient.post, RegistrationNativePlatformPublicAdapterArchivalKemPost.free,
      RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, isQueryBoundP_query_iff, Encapsulates]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.LowAccept' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.LowAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.lowAcceptDecidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.lowAcceptDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.low_encapsulations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.low_encapsulations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.WindowAccept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.WindowAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.windowAcceptDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.windowAcceptDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingWindow.compile_challenges
