-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
import BeaconcryptCore.Computational.RegistrationNativeKemReservation
import BeaconcryptCore.Computational.RegistrationNativeKemPoolSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCapsDraws

/-! Private KEM bills of the live KEM-first client (forward-secrecy lane), derived from the live public resource premise `LiveRespects`.

The live forward-secrecy adversary uses the original public commands plus live reads of private protocol fields. The KEM-first root route runs this adversary, lowered through the unchanged secrecy ledger, as a client of the ordinary indexed KEM service (`LiveFsKemProgram.client`). The IND-CCA hop needs two counts of private pool requests of that client: how many keys it creates and how many keys it reveals. This module derives both counts from the adversary's own budget, without any certificate about the whole client:

- creations are at most `budget.create`, exactly as in the archival bill `ArchivalKemSourceCaps.public_client_bills`, because a live read never creates a key and the ledger charges creations only to the original create command;
- reveals are at most `qRead`, the live read allowance: every read issues the existing `get` query and at most one pool `reveal` (only for a still-live Beacon KEM field), and no original command reveals a key.

The counts hold at three levels: for every live program (`live_bound`, `client_bound`), for the secrecy-ledger lowering of every live adversary from `LiveRespects` (`ledger_creates`, `ledger_reveals`), and for the complete live client (`public_client_bills`, and `public_bills` in the reservation/pool predicates used by the KEM selection lemmas).

The imported companion module `LiveFsKemCapsDraws` gives the per-request draw bills of the private KEM pool used by the same service (`create_draws`, `encapsulate_draws`, `decapsulate_draws`, `reveal_draws`, stated for the ordinary indexed KEM service over any ambient service, which is the pool of the live service): key generation costs at most `qKeygen` draws and encapsulation at most `qEncap` draws, from the existing premises `keygenBound` and `encapBound`; decapsulation costs nothing under the existing functional-decapsulation interface and a reveal costs nothing. The KEM-first route therefore needs no premise about the related-input early KEM game, which is the only object the older `kemBound` premise constrains. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalKemCaps (predicate)
open RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps (Active Creates)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

local notation "LiveSpec" => RegistrationNativePlatformPublicAdapterLiveFsKemSource.LiveSpec source KemSK

/-! ### The live charge of a query -/

/-- The private KEM kind a live query is charged to: an original low callback exactly as in the archival bill, a live read only to the reveal kind. -/
def LiveActive (kind : Kind) : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain ⊕ Request → Prop
  | .inl selected => Active kind selected
  | .inr _ => kind = .reveal

instance instDecidableLiveActive (kind : Kind) : DecidablePred (LiveActive kind) :=
  fun query => by
    cases query with
    | inl selected => exact inferInstanceAs (Decidable (Active kind selected))
    | inr request => exact inferInstanceAs (Decidable (kind = .reveal))

private theorem get_zero (kind : Kind) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient (n := n) (source := source) (E := E)
      (KemSK := KemSK)).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemInterface.getClient
  apply RegistrationNativePlatformPublicAdapterArchivalKemCaps.old_bound kind _ 0
  simp [RegistrationNativeKemServerInterface.get, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

/-- A routed live read issues one `get` and at most one pool `reveal`; it never creates a key. -/
theorem read_step (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (kind : Kind) (request : Request) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemInterface.readProgram (n := n) (E := E) (KemSK := KemSK) created credential
      request).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind)
      (if kind = .reveal then 1 else 0) := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemInterface.readProgram
  rw [← Nat.zero_add (if kind = .reveal then 1 else 0)]
  apply isQueryBoundP_bind (get_zero kind)
  intro client _reached
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemInterface.answer
  split
  · split
    · exact isQueryBoundP_pure _ _ _
    · split
      · unfold RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealKem
        rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        intro counted
        simp only [predicate, RegistrationNativeKemCompilerFootprint.predicate] at counted
        simp [counted]
      · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- Every live query keeps its charged private KEM allowance through the live compiler. -/
theorem live_step {checks : Checks} {setup : Setup base KemSK} (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (kind : Kind) (query : (LiveSpec).Domain) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemSource.liveFree (n := n) (E := E) (setup := setup) (checks := checks)
      created credential query).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind)
      (if LiveActive kind query then 1 else 0) := by
  cases query with
  | inl selected =>
      exact RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.low_step setup checks kind selected
  | inr request => exact read_step created credential kind request

/-- An arbitrary live program keeps its charged private KEM allowance through the live compiler. -/
theorem live_bound {checks : Checks} {setup : Setup base KemSK} (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (kind : Kind) (work : OracleComp (LiveSpec) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (LiveActive kind) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsKemSource.liveFree (n := n) (E := E) (setup := setup)
      (checks := checks) created credential) work).IsQueryBoundP
      (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap :=
  RawCtxSourceOpen.simulate_bound _ (LiveActive kind) _ _ cap bounded (live_step created credential kind)

/-- The history-keeping client wrapper issues exactly the queries of the wrapped program, so it keeps every query bill. -/
theorem history_bound (predicateLive : (LiveSpec).Domain → Prop) [DecidablePred predicateLive]
    (work : OracleComp (LiveSpec) Value) (cap : Nat) (bounded : work.IsQueryBoundP predicateLive cap)
    (history : History source KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemProgram.liveClient history work).IsQueryBoundP predicateLive cap := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemProgram.liveClient
  apply bounded.simulateQ_run_of_step <;> intro query charged current <;> cases query <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsKemNative.historyWrap, StateT.run] <;>
    rw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
  all_goals first
    | exact fun _counted => Nat.one_pos
    | exact fun counted => absurd counted charged

/-- The Rust-shaped history-keeping client keeps every query bill of the wrapped program. -/
theorem sourceClient_bound (predicateLive : (LiveSpec).Domain → Prop) [DecidablePred predicateLive]
    (work : OracleComp (LiveSpec) Value) (cap : Nat) (bounded : work.IsQueryBoundP predicateLive cap)
    (history : History source KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemProgram.sourceClient history work).IsQueryBoundP predicateLive cap := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemProgram.sourceClient
  rw [isQueryBoundP_map_iff]
  exact history_bound predicateLive work cap bounded history

/-- The compiled live client with its terminal `get` keeps the charged private KEM allowance of the live program. -/
theorem compiled_bound {Result : Type} {checks : Checks} {setup : Setup base KemSK}
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source) (kind : Kind)
    (program : OracleComp (LiveSpec) Result) (cap : Nat) (bounded : program.IsQueryBoundP (LiveActive kind) cap) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemProgram.compiled (n := n) (E := E) (setup := setup) (checks := checks)
      created credential program).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsKemProgram.compiled
  simpa only [Nat.add_zero] using isQueryBoundP_bind (live_bound created credential kind program cap bounded)
    (fun result _reached => isQueryBoundP_bind (get_zero kind) (fun terminal _reached => isQueryBoundP_pure _ _ 0))

/-- The work-generic live KEM client keeps the charged private KEM allowance of the live program. -/
theorem client_bound {checks : Checks} {setup : Setup base KemSK} (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (kind : Kind) (history : History source KemSK)
    (work : OracleComp (LiveSpec) Value) (cap : Nat) (bounded : work.IsQueryBoundP (LiveActive kind) cap) :
    (RegistrationNativePlatformPublicAdapterLiveFsKemProgram.client (n := n) (E := E) (setup := setup) (checks := checks)
      created credential history work).IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) kind) cap :=
  compiled_bound created credential kind _ cap (history_bound (LiveActive kind) work cap bounded history)

/-! ### Bills of the secrecy-ledger lowering from `LiveRespects` -/

section Ledger
variable {Reader Response : Type}

private def classify : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕ Request → Option (Fin 14)
  | .inl query => some (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))
  | .inr _ => none

private def allowance (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Option (Fin 14) → Nat
  | some kind => budget.cap kind
  | none => qRead

private def createCost (bounds : PqxdhDeploymentInterface.FreshBounds) : Option (Fin 14) → Nat
  | some kind => PqxdhDeploymentCompileSecrecy.wrapCost bounds 1 kind
  | none => 0

private def revealCost : Option (Fin 14) → Nat
  | some _ => 0
  | none => 1

private theorem classified {mode : PqxdhDeploymentInterface.Mode} (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects mode budget qRead work) (kind : Option (Fin 14)) :
    work.IsQueryBoundP (fun query => classify query = kind) (allowance budget qRead kind) := by
  cases kind with
  | none =>
      apply (isQueryBoundP_congr_pred (fun query => ?_)).mp bounded.2
      cases query <;> simp [classify]
  | some kind =>
      apply (isQueryBoundP_congr_pred (fun query => ?_)).mp (bounded.1 kind)
      cases query <;> simp [classify, RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind]

private theorem lower_step (selected : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower selected).IsQueryBoundP Creates
      (if RegistrationNativeLedgerCaps.coreKind selected = 1 then 1 else 0) := by
  rcases selected with coin | command
  · simp [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery,
      Creates, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower]
    all_goals repeat first
      | split
      | simp_all [RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, Creates,
      RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore,
      RegistrationNativePlatformPublicAdapterInterface.nativeCommand, RegistrationNativeLedgerCaps.coreKind,
      RegistrationNativeInterface.eraseCore, RegistrationNativeInterface.eraseCommand,
      PqxdhDeploymentCompileBudget.commandKind, isQueryBoundP_query_iff]

/-- One original public command, lowered through the unchanged stateful secrecy ledger from any ledger state, creates at most its original wrapper allowance of keys. -/
theorem original_step (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds mode query).run
      ledger).IsQueryBoundP Creates (PqxdhDeploymentCompileSecrecy.wrapCost bounds 1
        (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler
  rw [QueryImpl.apply_compose, ← QueryImpl.simulateQ_mapStateTBase_run]
  apply RawCtxSourceOpen.simulate_bound _ (fun selected => RegistrationNativeLedgerCaps.coreKind selected = 1) Creates _ _ ?_
    lower_step
  cases mode with
  | O =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper,
        RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query]
      exact RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds 1 _ ledger
  | P =>
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper, QueryImpl.apply_compose,
        RegistrationNativePlatformPublicAdapterInterface.modeAdapter, simulateQ_spec_query,
        RegistrationNativeInterface.observe_project, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
      exact RegistrationNativeLedgerCaps.step_bound crypto codec serverKid bounds 1 _ ledger

private theorem create_step (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode).Domain)
    (ledger : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler crypto codec serverKid bounds mode query).run
      ledger).IsQueryBoundP (LiveActive .create) (createCost bounds (classify query)) := by
  cases query with
  | inl query =>
      apply RawCtxSourceOpen.simulate_bound _ Creates (LiveActive .create) _ _
        (original_step crypto codec serverKid bounds mode query ledger)
      intro selected
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.embed]
      rw [isQueryBoundP_query_iff]
      intro active
      simp only [LiveActive, Active, true_and] at active
      simp [active]
  | inr request =>
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.read_step, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro active
      simp [LiveActive] at active

private theorem reveal_step (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode).Domain)
    (ledger : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler crypto codec serverKid bounds mode query).run
      ledger).IsQueryBoundP (LiveActive .reveal) (revealCost (classify query)) := by
  cases query with
  | inl query =>
      apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) (LiveActive .reveal) _ _ (isQueryBoundP_false _ _)
      intro selected
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.embed]
      rw [isQueryBoundP_query_iff]
      intro active
      simp [LiveActive, Active] at active
  | inr request =>
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.read_step, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro _active
      simp [classify, revealCost]

/-- The live secrecy-ledger lowering of a `LiveRespects` adversary creates at most `budget.create` keys: reads create none. -/
theorem ledger_creates (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) (budget : PqxdhDeploymentInterface.Budget)
    (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects mode budget qRead work) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program crypto codec serverKid bounds mode work).IsQueryBoundP
      (LiveActive .create) budget.create := by
  have total := FinitePartitionQueryBounds.weighted_bound classify (createCost bounds) (allowance budget qRead)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler crypto codec serverKid bounds mode) (LiveActive .create)
    work (classified budget qRead work bounded) (create_step crypto codec serverKid bounds mode) RegistrationNativeLedger.empty
  have bill : (∑ kind : Option (Fin 14), createCost bounds kind * allowance budget qRead kind) = budget.create := by
    rw [Fintype.sum_option]
    simp [createCost, allowance, Fin.sum_univ_succ, PqxdhDeploymentCompileSecrecy.wrapCost, PqxdhDeploymentInterface.Budget.cap]
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program
  rw [bill] at total
  exact total

/-- The live secrecy-ledger lowering of a `LiveRespects` adversary reveals at most `qRead` keys: original commands reveal none. -/
theorem ledger_reveals (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode) (budget : PqxdhDeploymentInterface.Budget)
    (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects mode budget qRead work) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program crypto codec serverKid bounds mode work).IsQueryBoundP
      (LiveActive .reveal) qRead := by
  have total := FinitePartitionQueryBounds.weighted_bound classify revealCost (allowance budget qRead)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.handler crypto codec serverKid bounds mode) (LiveActive .reveal)
    work (classified budget qRead work bounded) (reveal_step crypto codec serverKid bounds mode) RegistrationNativeLedger.empty
  have bill : (∑ kind : Option (Fin 14), revealCost kind * allowance budget qRead kind) = qRead := by
    rw [Fintype.sum_option]
    simp [revealCost, allowance]
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program
  rw [bill] at total
  exact total

/-- The complete live KEM client of a `LiveRespects` adversary creates at most `budget.create` keys and reveals at most `qRead` keys, derived from the adversary's public budget and read allowance only. -/
theorem public_client_bills (setup : Setup base KemSK) (checks : Checks) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects mode budget qRead work)
    (history : History source KemSK) :
    let client := RegistrationNativePlatformPublicAdapterLiveFsKemProgram.client (n := n) (E := E) (setup := setup)
      (checks := checks) created credential history
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program setup.source.crypto codec serverKeyId bounds mode work)
    client.IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
      client.IsQueryBoundP (predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) qRead :=
  ⟨client_bound created credential .create history _ budget.create
      (ledger_creates setup.source.crypto codec serverKeyId bounds mode budget qRead work bounded),
    client_bound created credential .reveal history _ qRead
      (ledger_reveals setup.source.crypto codec serverKeyId bounds mode budget qRead work bounded)⟩

/-- The same two bills in the creation-reservation and pool-reveal predicates used by the ordinary KEM selection lemmas. -/
theorem public_bills (setup : Setup base KemSK) (checks : Checks) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects mode budget qRead work)
    (history : History source KemSK) :
    let client := RegistrationNativePlatformPublicAdapterLiveFsKemProgram.client (n := n) (E := E) (setup := setup)
      (checks := checks) created credential history
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program setup.source.crypto codec serverKeyId bounds mode work)
    client.IsQueryBoundP (RegistrationNativeKemReservation.IsCreate
        (ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E) (KemSK := KemSK)) budget.create ∧
      client.IsQueryBoundP (RegistrationNativeKemPoolSource.IsReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalKemInterface.Ambient n source E) (KemSK := KemSK)) qRead := by
  have bills := public_client_bills (n := n) (E := E) setup checks created credential codec serverKeyId bounds mode budget qRead
    work bounded history
  constructor
  · apply (isQueryBoundP_congr_pred (p := predicate .create) ?_).mp bills.1
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [predicate, RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemReservation.IsCreate]
    · rfl
  · apply (isQueryBoundP_congr_pred (p := predicate .reveal) ?_).mp bills.2
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [predicate, RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemPoolSource.IsReveal]
    · rfl

end Ledger

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.LiveActive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.LiveActive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.instDecidableLiveActive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.instDecidableLiveActive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.read_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.live_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.live_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.live_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.live_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.history_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.sourceClient_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.sourceClient_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.compiled_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.compiled_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.client_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.client_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.original_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.original_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.ledger_creates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.ledger_creates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.ledger_reveals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.ledger_reveals

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.public_client_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.public_client_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.public_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemCaps.public_bills
