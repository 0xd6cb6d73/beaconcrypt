-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedEarly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps
/-! The ordinal-indexed archival compiler derives its ordinary KEM creation/no-reveal bills from the original admitted public program. Ordinary encapsulation, exact capture, normalized reveal and adaptive post work create no indexed KEM capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
open RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate (Low Post annotated post program)
open RegistrationNativePlatformPublicAdapterArchivalWordModeEarly (RootAmbient RoutedSpec)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

abbrev RoutedAmbient := RootAmbient (n := n) (source := source) (E := E) + RegistrationNativeKemInterface.EncapsulationSpec
abbrev predicate (kind : Kind) := RegistrationNativeKemCompilerFootprint.predicate
  (RoutedAmbient (n := n) (source := source) (E := E)) KemSK kind

def Active (kind : Kind) : (Spec (n := n) (source := source)).Domain → Prop
  | .inl (_, query) => RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind query
  | .inr _ => False
instance (kind : Kind) : DecidablePred (Active (n := n) (source := source) kind) := fun query => by
  cases query <;> dsimp only [Active] <;> infer_instance

/-- Public ordinary encapsulation routing preserves the exact private indexed creation/reveal allowance on every reply. -/
theorem route_bound (kind : Kind) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP
      (RegistrationNativeKemCompilerFootprint.predicate (RootAmbient (n := n) (source := source) (E := E)) KemSK kind) cap) :
    (simulateQ (RegistrationNativeKemRouting.route exposed) work).IsQueryBoundP (predicate (KemSK := KemSK) kind) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ _ cap bounded
  intro query
  rcases query with ambient | (pool | key)
  · simp [RegistrationNativeKemRouting.route, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases pool <;> cases kind <;> simp [RegistrationNativeKemRouting.route, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases exposed <;> simp [RegistrationNativeKemRouting.route, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- Reifying roots and selecting a public Accept route do not change a source-derived private KEM allowance. -/
theorem root_bound (kind : Kind) (exposed : Bool)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.predicate (KemSK := KemSK) kind) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile exposed) work).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) cap := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.compile
  rw [QueryImpl.simulateQ_compose]
  exact route_bound kind exposed _ cap (RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.reassociate_bound kind work cap bounded)


/-- Each complete actual indexed callback retains its original private KEM allowance, independently of the selected ordinal and all source replies. -/
theorem query_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (selectedAccept : Nat) (kind : Kind) (query : (Spec (n := n) (source := source)).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (E := E) setup checks selectedAccept query).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) (if Active kind query then 1 else 0) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile
  apply root_bound
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.actual, Active] using
      RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.low_step (n := n) (source := source) (E := E) setup checks kind lowQuery
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.actual, Active, ite_false] using
      RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.get_zero (n := n) (source := source) (E := E) (KemSK := KemSK) kind
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.actual, Active, ite_false] using
      RegistrationNativePlatformPublicAdapterArchivalRootTypedCaps.post_zero (n := n) (source := source) (E := E) setup kind
        (RegistrationNativePlatformPublicAdapterArchivalPost.Spec.query postQuery)


private theorem annotated_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind) (query : Low.Domain) (past : Archive) :
    ((annotated (n := n) (source := source) created query).run past).IsQueryBoundP (Active (n := n) (source := source) kind)
      (if RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind query then 1 else 0) := by
  by_cases counted : RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind query
  all_goals simp [annotated, StateT.run, Active, counted, isQueryBoundP_query_bind_iff]

private theorem annotated_program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind)
    (first : OracleComp Low Value) (cap : Nat)
    (bounded : first.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind) cap) (past : Archive) :
    ((simulateQ (annotated (n := n) (source := source) created) first).run past).IsQueryBoundP (Active (n := n) (source := source) kind) cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using annotated_counted created kind query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using annotated_counted created kind query state) past

private theorem post_counted (kind : Kind) (work : OracleComp Post Value) :
    (simulateQ (post (n := n) (source := source)) work).IsQueryBoundP (Active (n := n) (source := source) kind) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  intro query _
  simp [post, Active, isQueryBoundP_query_iff]

/-- The actual indexed capture/reveal/post template spends only the original first-phase private capability allowance; all archive and later observation work is included. -/
theorem program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind)
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) (cap : Nat)
    (bounded : first.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind) cap) :
    (program created initial past first after).IsQueryBoundP (Active (n := n) (source := source) kind) cap := by
  unfold program
  rw [← Nat.add_zero cap]
  apply isQueryBoundP_bind (annotated_program_counted created kind first cap bounded past)
  intro result _
  rw [← Nat.zero_add 0]
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [Active, isQueryBoundP_query_iff]
  · intro terminal _
    exact post_counted kind _


/-- The routed complete archival client retains precisely the first-phase source allowance; metadata, capture and adaptive post queries add no indexed capability. -/
theorem program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (selectedAccept : Nat) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (kind : Kind)
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) (cap : Nat)
    (bounded : first.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active kind) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (E := E) setup checks selectedAccept)
      (program created initial past first after)).IsQueryBoundP (predicate (KemSK := KemSK) kind) cap :=
  (program_counted created kind initial past first after cap bounded).simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using query_bound (n := n) (source := source) (E := E) setup checks selectedAccept kind query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using query_bound (n := n) (source := source) (E := E) setup checks selectedAccept kind query)

/-- The actual bounded public source program derives both private KEM bills for the complete archival first/reveal/post client, without a supplied whole-client certificate. -/
theorem public_client_bills {Reader Response : Type} (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) (selectedAccept : Nat)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (budget : PqxdhDeploymentInterface.Budget)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget work)
    (initial : RegistrationNativeKemServerState.State n source) (past : RegistrationNativePlatformPublicAdapterArchivalCapture.Archive)
    (after : RustM (Value × RegistrationNativeLedger.State) → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool) :
    let first := RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto codec serverKeyId bounds mode work
    let client := simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (E := E) setup checks selectedAccept)
      (program created initial past first after)
    client.IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
      client.IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) 0 := by
  dsimp only
  constructor
  · apply program_bound setup checks selectedAccept created .create
    apply (isQueryBoundP_congr_pred (p := RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Creates) (p' := RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active .create) (fun selected => by simp [RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active])).mp
    exact RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.public_creates setup.source.crypto codec serverKeyId bounds mode work budget bounded
  · apply program_bound setup checks selectedAccept created .reveal
    apply (isQueryBoundP_congr_pred (p := fun _ => False) (p' := RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active .reveal) (fun selected => by simp [RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.Active])).mp
    exact isQueryBoundP_false
      (RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto codec serverKeyId bounds mode work) 0

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.route_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.route_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.root_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.root_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.program_counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.program_counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.public_client_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.public_client_bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps
