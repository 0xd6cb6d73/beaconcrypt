-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
import BeaconcryptCore.Computational.PqxdhDeploymentCompileSecrecy
/-! Counting lower send attempts of the actual ordinary record interface. Every original public query is compiled by the literal mode wrapper, the original secrecy ledger and the platform lowering into a lower callback program. This module shows that this program makes at most one lower send attempt (`LiveFsCeilingRegistration.lowCost`) when the public query is a Server send, a Beacon send, a test or a fresh query, and none otherwise. A test draws its hidden bit and sends one of its two alternatives on one handle; a fresh query samples its message and sends it once; refused tests and fresh queries send nothing; oversized sends become one private refusal attempt. Under the live resource predicate `LiveRespects`, the public queries of these four classes are at most `budget.sends` on every execution path. A generic counting lemma turns a per-query cost law of a stateful handler into a bound on the whole simulated program. These are operational counting facts, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount
open RegistrationNativePlatformPublicAdapterLiveFsCeilingNative (rawCost)
open RegistrationNativePlatformPublicAdapterLiveFsCeilingRegistration (lowCost)

/-- A state invariant indexed by a counter, raised by each query's cost of at most one, is raised by at most the query bound of the whole simulated program. -/
theorem counted {ι κ σ α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ (OracleComp target))) (cost : ι → Nat) (unit : ∀ query, cost query ≤ 1)
    (Inv : Nat → σ → Prop) (mono : ∀ k d s, Inv k s → Inv (k + d) s)
    (step : ∀ query k s, Inv k s → ∀ result ∈ support ((impl query).run s), Inv (k + cost query) result.2)
    (work : OracleComp spec α) (bound : Nat) (bounded : work.IsQueryBoundP (fun query => cost query = 1) bound)
    (k : Nat) (s : σ) (prior : Inv k s) :
    ∀ result ∈ support ((simulateQ impl work).run s), Inv (k + bound) result.2 := by
  induction work using OracleComp.inductionOn generalizing bound k s with
  | pure value =>
    intro result reached
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact mono k bound s prior
  | query_bind query next ih =>
    intro result reached
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind] at reached
    obtain ⟨middle, called, reached⟩ := (MonadAttach.mem_support_bind).mp reached
    have first := step query k s prior middle called
    by_cases hit : cost query = 1
    · have positive : 0 < bound := bounded.1.resolve_left (not_not.mpr hit)
      have rest := bounded.2 middle.1
      simp only [hit, ↓reduceIte] at rest
      have later := ih middle.1 (bound - 1) rest (k + cost query) middle.2 first result reached
      rw [hit] at later
      have same : k + 1 + (bound - 1) = k + bound := by omega
      rwa [same] at later
    · have zero : cost query = 0 := by have := unit query; omega
      have rest := bounded.2 middle.1
      simp only [hit, ↓reduceIte] at rest
      have later := ih middle.1 bound rest (k + cost query) middle.2 first result reached
      rwa [zero, Nat.add_zero] at later

/-- Stateful query-bound transfer: if every handler call issues at most one target query of the selected kind, and only for a selected source query, the whole simulated program issues at most the source bound. -/
theorem run_bound {ι κ σ α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ (OracleComp target))) (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (step : ∀ query s, ((impl query).run s).IsQueryBoundP q (if p query then 1 else 0))
    (work : OracleComp spec α) (bound : Nat) (bounded : work.IsQueryBoundP p bound) (s : σ) :
    ((simulateQ impl work).run s).IsQueryBoundP q bound := by
  induction work using OracleComp.inductionOn generalizing bound s with
  | pure value => simp
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    refine (isQueryBoundP_bind (step query s) (fun middle _ => ih middle.1 _ (bounded.2 middle.1) middle.2)).mono ?_
    split_ifs with hit
    · have positive : 0 < bound := bounded.1.resolve_left (not_not.mpr hit)
      omega
    · omega

/-- The send cost of an original secrecy-layer native query: one for a Server or Beacon send. -/
def oldCost : PqxdhDeploymentInterface.Spec.Domain → Nat
  | .inr (.serverSend _ _) | .inr (.beaconSend _ _) => 1
  | _ => 0

/-- The send cost of an original complete native query: one for a Server or Beacon send, a test or a fresh query. -/
def fullCost : RegistrationNativeInterface.Query → Nat
  | .inl core => rawCost core
  | .inr _ => 1

/-- The send cost of an original public query. -/
def publicCost (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) : Nat :=
  fullCost (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)

private theorem raw_unit (query : RegistrationNativeInterface.Spec.Domain) : rawCost query ≤ 1 := by
  rcases query with coin | command
  · exact Nat.zero_le _
  · cases command <;> simp [rawCost]

theorem low_unit (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : lowCost query ≤ 1 :=
  raw_unit _

theorem public_unit (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) : publicCost query ≤ 1 := by
  rcases query with core | secrecy
  · exact raw_unit _
  · exact le_refl _

private theorem coin_zero (bound : Nat) :
    (PqxdhDeploymentSecrecy.coin bound).IsQueryBoundP (fun query => oldCost query = 1) 0 := by
  unfold PqxdhDeploymentSecrecy.coin
  rw [isQueryBoundP_query_iff]
  intro hit
  simp [oldCost] at hit

private theorem uniform_zero (length : Nat) :
    (PqxdhDeploymentSecrecy.uniformBytes length).IsQueryBoundP (fun query => oldCost query = 1) 0 := by
  induction length with
  | zero => trivial
  | succ length ih =>
    unfold PqxdhDeploymentSecrecy.uniformBytes
    exact isQueryBoundP_bind (n := 0) (m := 0) (coin_zero 255)
      fun _ _ => isQueryBoundP_bind (n := 0) (m := 0) ih fun _ _ => trivial

private theorem draw_zero : PqxdhDeploymentSecrecy.drawBit.IsQueryBoundP (fun query => oldCost query = 1) 0 := by
  unfold PqxdhDeploymentSecrecy.drawBit
  rw [isQueryBoundP_map_iff]
  exact coin_zero 1

private theorem send_one (handle : PqxdhDeploymentInterface.Handle) (plaintext : Pqxdh.Bytes) :
    (PqxdhDeploymentSecrecy.send handle plaintext).IsQueryBoundP (fun query => oldCost query = 1) 1 := by
  cases handle <;>
  · unfold PqxdhDeploymentSecrecy.send
    rw [isQueryBoundP_query_iff]
    intro _
    exact Nat.one_pos

private theorem secrecy_one (crypto : Pqxdh.Crypto) {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (secrecy : PqxdhDeploymentInterface.Secrecy)
    (ledger : PqxdhDeploymentSecrecy.Ledger) :
    ((PqxdhDeploymentSecrecy.ledgerImpl crypto codec serverKid bounds (.inr secrecy)).run ledger).IsQueryBoundP
      (fun query => oldCost query = 1) 1 := by
  have pureBound : ∀ (value : Option RawCtxSourceSend.Encrypted × PqxdhDeploymentSecrecy.Ledger) (bound : Nat),
      (pure value : OracleComp PqxdhDeploymentInterface.Spec _).IsQueryBoundP (fun query => oldCost query = 1) bound :=
    fun _ _ => trivial
  rcases secrecy with ⟨handle, left, right⟩ | ⟨handle, length⟩
  · simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run]
    split
    · split
      · exact isQueryBoundP_bind (n := 0) (m := 1) draw_zero fun _ _ =>
          isQueryBoundP_bind (n := 1) (m := 0) (send_one handle _) fun _ _ => pureBound _ 0
      · split
        · exact isQueryBoundP_bind (n := 1) (m := 0) (send_one handle _) fun _ _ => pureBound _ 0
        · exact pureBound _ _
    · exact pureBound _ _
  · simp only [PqxdhDeploymentSecrecy.ledgerImpl, StateT.run]
    split
    · exact isQueryBoundP_bind (n := 0) (m := 1) (uniform_zero length) fun _ _ =>
        isQueryBoundP_bind (n := 1) (m := 0) (send_one handle _) fun _ _ => pureBound _ 0
    · exact pureBound _ _

private theorem legacy_step (query : PqxdhDeploymentInterface.Spec.Domain) :
    (RegistrationNativeLedger.legacyLift query).IsQueryBoundP (fun native => rawCost native = 1)
      (if oldCost query = 1 then 1 else 0) := by
  rcases query with coin | command
  · simp only [RegistrationNativeLedger.legacyLift]
    refine (isQueryBoundP_query_iff ..).mpr ?_
    intro hit
    simp [rawCost] at hit
  · cases command <;> simp only [RegistrationNativeLedger.legacyLift] <;> refine (isQueryBoundP_query_iff ..).mpr ?_ <;>
      intro hit <;> simp_all [rawCost, oldCost]

/-- Each original complete native query, run by the original ledger from any state, issues at most its send cost of native send queries. -/
theorem ledger_step (crypto : Pqxdh.Crypto) {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.Query)
    (state : RegistrationNativeLedger.State) :
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run state).IsQueryBoundP
      (fun native => rawCost native = 1) (if fullCost query = 1 then 1 else 0) := by
  rcases query with core | secrecy
  · simp only [RegistrationNativeLedger.handler, StateT.run]
    rw [isQueryBoundP_map_iff]
    refine (isQueryBoundP_query_iff ..).mpr ?_
    intro hit
    simp only [fullCost, hit, ite_true, Nat.one_pos]
  · simp only [RegistrationNativeLedger.handler, StateT.run]
    rw [isQueryBoundP_map_iff]
    simp only [fullCost, ite_true]
    exact RawCtxSourceOpen.simulate_bound RegistrationNativeLedger.legacyLift (fun query => oldCost query = 1)
      (fun native => rawCost native = 1) _ 1 (secrecy_one crypto codec serverKid bounds secrecy state.ledger) legacy_step

private theorem dite_bound {ι α : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p] (n : Nat)
    (c : Prop) [Decidable c] (yes : c → OracleComp spec α) (no : ¬c → OracleComp spec α)
    (left : ∀ h, (yes h).IsQueryBoundP p n) (right : ∀ h, (no h).IsQueryBoundP p n) :
    (dite c yes no).IsQueryBoundP p n := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]
    exact left h
  · simp only [h, ↓reduceDIte]
    exact right h

/-- The platform lowering turns each native query into at most one lower callback, a lower send attempt exactly for a native send. -/
theorem lower_step (query : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLedgerCompile.lower query).IsQueryBoundP (fun low => lowCost low = 1)
      (if rawCost query = 1 then 1 else 0) := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery]
    refine (isQueryBoundP_query_iff ..).mpr ?_
    intro hit
    simp [lowCost, rawCost, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore] at hit
  · cases command <;> simp only [RegistrationNativePlatformPublicAdapterLedgerCompile.lower,
      RegistrationNativePlatformPublicAdapterLowSpec.publicQuery] <;> (repeat' split) <;>
      (try apply dite_bound) <;> (try intro _) <;>
      first
      | trivial
      | (refine (isQueryBoundP_query_iff ..).mpr ?_; intro hit;
         simp_all [lowCost, rawCost, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery,
           RegistrationNativePlatformPublicAdapterInterface.nativeCore,
           RegistrationNativePlatformPublicAdapterInterface.nativeCommand])

private theorem upper_step (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.upper mode query).IsQueryBoundP
      (fun full => fullCost full = 1) (publicCost query) := by
  have single : ∀ bound, (fullCost (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 1 → 0 < bound) →
      OracleComp.IsQueryBoundP ((RegistrationNativeInterface.ModeSpec mode).query (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) :
        OracleComp (RegistrationNativeInterface.ModeSpec mode) _) (fun full => fullCost full = 1) bound := by
    intro bound positive
    exact (isQueryBoundP_query_iff ..).mpr positive
  have positive : fullCost (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 1 → 0 < publicCost query := by
    intro hit
    simp only [publicCost, hit, Nat.one_pos]
  cases mode with
  | O => exact single _ positive
  | P =>
    change (simulateQ RegistrationNativeInterface.observeFull
      ((RegistrationNativeInterface.ModeSpec .P).query (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) :
        OracleComp (RegistrationNativeInterface.ModeSpec .P) _)).IsQueryBoundP _ _
    apply RawCtxSourceOpen.simulate_bound RegistrationNativeInterface.observeFull (fun full => fullCost full = 1)
      (fun full => fullCost full = 1) _ _ (single _ positive)
    intro full
    rcases full with (coin | command) | secrecy
    · simp only [RegistrationNativeInterface.observeFull]
      refine (isQueryBoundP_query_iff ..).mpr ?_
      intro hit
      simp [hit]
    · simp only [RegistrationNativeInterface.observeFull]
      refine (isQueryBoundP_query_bind_iff ..).mpr ⟨?_, fun _ => trivial⟩
      by_cases hit : fullCost (.inl (.inr command)) = 1
      · exact Or.inr (by simp [hit])
      · exact Or.inl hit
    · simp only [RegistrationNativeInterface.observeFull]
      refine (isQueryBoundP_query_iff ..).mpr ?_
      intro hit
      simp [hit]

/-- Every original public query, compiled through the literal mode wrapper, ledger and lowering from any ledger state, makes at most its send cost of lower send attempts. -/
theorem original_step (crypto : Pqxdh.Crypto) {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) (ledger : RegistrationNativeLedger.State) :
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codec serverKid bounds mode query).run
      ledger).IsQueryBoundP (fun low => lowCost low = 1) (publicCost query) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler, QueryImpl.apply_compose]
  rw [← QueryImpl.simulateQ_mapStateTBase_run]
  apply RawCtxSourceOpen.simulate_bound RegistrationNativePlatformPublicAdapterLedgerCompile.lower
    (fun native => rawCost native = 1) (fun low => lowCost low = 1) _ _ _ lower_step
  exact run_bound _ (fun full => fullCost full = 1) (fun native => rawCost native = 1)
    (ledger_step crypto codec serverKid bounds) _ _ (upper_step mode query) ledger

private theorem union_bound {Q A : Type} {spec : OracleSpec Q} (first second : Q → Prop) [DecidablePred first] [DecidablePred second]
    (work : OracleComp spec A) (left right : Nat)
    (firstCap : work.IsQueryBoundP first left) (secondCap : work.IsQueryBoundP second right) :
    work.IsQueryBoundP (fun query => first query ∨ second query) (left + right) := by
  induction work using OracleComp.inductionOn generalizing left right with
  | pure value => trivial
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at firstCap secondCap ⊢
    constructor
    · by_cases a : first query <;> by_cases b : second query <;>
        simp_all only [not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true] <;> omega
    · intro reply
      apply (ih reply _ _ (firstCap.2 reply) (secondCap.2 reply)).mono
      by_cases a : first query <;> by_cases b : second query <;>
        simp_all only [ite_true, ite_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true] <;> omega

/-- The send cost of a record-model query: the public send cost, and zero for every live read. -/
def recordCost {source : RegistrationNativeMldsa.Source} {KemSK : Type} {mode : PqxdhDeploymentInterface.Mode} :
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode).Domain → Nat
  | .inl query => publicCost query
  | .inr _ => 0

private theorem class_cost (query : RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain) :
    publicCost query = 1 ↔
      (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 8 ∨
        RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 10 ∨
        RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 12 ∨
        RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = 13) := by
  rcases query with (coin | command) | secrecy
  · simp [publicCost, fullCost, rawCost, RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativeInterface.queryClass,
      RegistrationNativeInterface.eraseQuery, RegistrationNativeInterface.eraseCore, PqxdhDeploymentInterface.queryClass]
  · cases command <;> simp [publicCost, fullCost, rawCost, RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
      RegistrationNativeInterface.queryClass, RegistrationNativeInterface.eraseQuery, RegistrationNativeInterface.eraseCore,
      RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.queryClass]
  · cases secrecy <;> simp [publicCost, fullCost, RegistrationNativePlatformPublicAdapterInterface.nativeQuery,
      RegistrationNativePlatformPublicAdapterInterface.nativeSecrecy, RegistrationNativeInterface.queryClass,
      RegistrationNativeInterface.eraseQuery, PqxdhDeploymentInterface.queryClass]

/-- Under the live resource predicate, every execution path of the record-model client makes at most `budget.sends` public Server sends, Beacon sends, tests and fresh queries. -/
theorem sends_bound {source : RegistrationNativeMldsa.Source} {KemSK Value : Type} (mode : PqxdhDeploymentInterface.Mode)
    (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work) :
    work.IsQueryBoundP (fun query => recordCost (source := source) (KemSK := KemSK) (mode := mode) query = 1) budget.sends := by
  have kind := bounded.1
  have last := union_bound _ _ work _ _ (kind 12) (kind 13)
  have rest := union_bound _ _ work _ _ (kind 10) last
  have all := union_bound _ _ work _ _ (kind 8) rest
  have total : budget.cap 8 + (budget.cap 10 + (budget.cap 12 + budget.cap 13)) = budget.sends := by
    simp [PqxdhDeploymentInterface.Budget.cap, PqxdhDeploymentInterface.Budget.sends, Nat.add_assoc]
  rw [total] at all
  refine (isQueryBoundP_congr_pred (fun query => ?_)).mp all
  rcases query with query | request
  · simp only [RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind, decide_eq_true_eq, recordCost]
    exact (class_cost query).symm
  · simp [RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind, recordCost]

theorem record_unit {source : RegistrationNativeMldsa.Source} {KemSK : Type} {mode : PqxdhDeploymentInterface.Mode}
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode).Domain) :
    recordCost query ≤ 1 := by
  rcases query with query | request
  · exact public_unit query
  · exact Nat.zero_le _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.run_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.run_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.oldCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.oldCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.fullCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.fullCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.publicCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.publicCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.low_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.low_unit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.public_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.public_unit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.ledger_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.ledger_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.lower_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.lower_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.original_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.original_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.recordCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.recordCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.sends_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.sends_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.record_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingCount.record_unit
