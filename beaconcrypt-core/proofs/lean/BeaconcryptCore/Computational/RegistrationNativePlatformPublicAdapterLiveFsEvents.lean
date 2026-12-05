-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
import BeaconcryptCore.Computational.RegistrationNativeLorEvents

/-! Events of the live forward-secrecy record experiment (`PublicAdapterForwardSecrecy.record_lor`). A record target is a session coordinate (parsed Server accept ordinal, honest Beacon KEM creation index), which is the shared `TargetCoordinates.Target` type, together with a sending direction and a lineage depth below `budget.sends + 2`. A private witness names the target, the honest Beacon owner holding the target KEM key, the registration-session handles of the Server tokens linked to the target session, and the list of blocked 32-byte values (session root, initial chains, target-lineage chains up to the tested depth and the target message key). Freshness has two parts. The structural part says that no read ever returned a value for the target Beacon's KEM secret or for the root or root input of a linked Server token. The byte part is the existing `RecordFresh` check: no read reply, under any owner or field name, carried bytes equal to a blocked value. Reads of identity seeds, ML-DSA signing keys, DH secrets, other owners' KEM secrets, other tokens and unblocked chains leave freshness unchanged apart from the byte check, and rejected reads (`none`) never matter. Eligibility additionally requires the public filter and exactly one test admitted by the original secrecy ledger (its own admitted-test counter is one). The events are parametric in the witness function, which a later module computes from the private source log and read history. The resource predicate `LiveRespects` is the original per-class `Respects` budget on the public part plus a bound on the number of live reads. This module states events and their bookkeeping laws only; it contains no probability statement and no security claim. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History Request Secret note tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (RecordFresh recordValues)
open PqxdhDeploymentInterface (Budget Mode)

/-- The session coordinate of a live target: the shared target type `(parsed accept ordinal, KEM creation index)`. -/
abbrev Session (budget : Budget) := RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget

/-- The sending role of the tested record. -/
inductive Direction where
  | beaconToServer
  | serverToBeacon
  deriving DecidableEq

/-- The two directions are finite. -/
instance instFintypeDirection : Fintype Direction :=
  ⟨{.beaconToServer, .serverToBeacon}, fun direction => by cases direction <;> simp⟩

/-- Number of admitted lineage depths, written `(S+2)` in the bound ledger (S = `budget.sends`). -/
def depthBound (budget : Budget) : Nat := budget.sends + 2

/-- A record target: session coordinate, sending direction and lineage depth. -/
structure Target (budget : Budget) where
  session : Session budget
  direction : Direction
  depth : Fin (depthBound budget)
  deriving DecidableEq

/-- Targets are finite, through the coordinate triple. -/
instance instFintypeTarget (budget : Budget) : Fintype (Target budget) :=
  Fintype.ofEquiv (Session budget × Direction × Fin (depthBound budget))
    ⟨fun triple => ⟨triple.1, triple.2.1, triple.2.2⟩, fun τ => (τ.session, τ.direction, τ.depth),
      fun _ => rfl, fun _ => rfl⟩

/-- Private eligibility witness. It is computed by the experiment's event from private source data and is never given to the adversary. `owner` is the honest Beacon owner index holding the target KEM key (not identified with the KEM creation index), `tokens` are the registration-session handles of the Server tokens linked to the target session, and `blocked` are the 32-byte values whose disclosure under any name makes the target ineligible. -/
structure Witness (budget : Budget) where
  target : Target budget
  owner : Nat
  tokens : List Nat
  blocked : List ratchet.RatchetChain

variable {source : RegistrationNativeMldsa.Source} {KemSK Value Log : Type} {budget : Budget}

/-- A read address that may return a value without breaking the structural freshness of `w`: it is not the target Beacon's KEM secret and not the root or root input of a linked Server token. -/
def Allowed (w : Witness budget) (request : Request) : Prop :=
  request ≠ .beacon w.owner .kem ∧ ∀ t ∈ w.tokens, request ≠ .tokenRoot t ∧ request ≠ .tokenInput t

/-- Structural freshness: every read that returned a value was at an allowed address. -/
def StructFresh (w : Witness budget) (h : History source KemSK) : Prop :=
  ∀ entry ∈ h.observations, entry.2.2.isSome = true → Allowed w entry.2.1

/-- Freshness of the target: structural freshness and byte freshness of the blocked values. -/
def Fresh (w : Witness budget) (h : History source KemSK) : Prop :=
  StructFresh w h ∧ RecordFresh w.blocked [] h

/-- The original secrecy ledger admitted exactly one test: its admitted-test counter is one. -/
def SingleTest (state : RegistrationNativeLedger.State) : Prop :=
  state.ledger.test.map PqxdhDeploymentSecrecy.TestState.count = some 1

/-- The shape of a private witness function: from the first-phase value with its ledger state, the private source log and the read history. -/
abbrev WitnessFn (budget : Budget) (source : RegistrationNativeMldsa.Source) (KemSK Value Log : Type) :=
  Value × RegistrationNativeLedger.State → Log → History source KemSK → Option (Witness budget)

section events
variable (witness : WitnessFn budget source KemSK Value Log)

open Classical in
/-- Eligibility for target `τ`: the public filter accepts, the ledger admitted exactly one test, and the witness exists, names `τ` and is fresh. -/
noncomputable def eligibleAt (filter : RegistrationNativeLorEvents.Filter Value) (τ : Target budget)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK) : Bool :=
  decide (filter (value.1, value.2.transcript.map RegistrationNativeLedgerHiding.view) = true ∧ SingleTest value.2 ∧
    ∃ w, witness value log h = some w ∧ w.target = τ ∧ Fresh w h)

open Classical in
/-- Winning for target `τ`: eligibility and a correct guess of the original ledger test bit. -/
noncomputable def winningAt (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (τ : Target budget)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK) : Bool :=
  eligibleAt witness filter τ value log h &&
    decide (value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess value.1))

open Classical in
/-- The record event: winning (`winning = true`) or eligibility (`winning = false`) for some target. -/
noncomputable def record (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK) : Bool :=
  decide (∃ τ, (if winning then winningAt witness filter guess τ else eligibleAt witness filter τ) value log h = true)

variable (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)

open Classical in
theorem eligibleAt_iff (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : History source KemSK) :
    eligibleAt witness filter τ value log h = true ↔
      filter (value.1, value.2.transcript.map RegistrationNativeLedgerHiding.view) = true ∧ SingleTest value.2 ∧
        ∃ w, witness value log h = some w ∧ w.target = τ ∧ Fresh w h := by
  unfold eligibleAt
  exact decide_eq_true_iff

theorem winningAt_iff (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : History source KemSK) :
    winningAt witness filter guess τ value log h = true ↔
      eligibleAt witness filter τ value log h = true ∧
        value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.bit = some (guess value.1) := by
  unfold winningAt
  rw [Bool.and_eq_true, decide_eq_true_iff]

/-- Winning implies eligibility. -/
theorem winningAt_eligibleAt (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : History source KemSK) (won : winningAt witness filter guess τ value log h = true) :
    eligibleAt witness filter τ value log h = true :=
  ((winningAt_iff witness filter guess τ value log h).mp won).1

/-- At most one target is eligible in each outcome, because the witness is a function of the outcome. -/
theorem eligibleAt_unique (τ τ' : Target budget) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : History source KemSK) (first : eligibleAt witness filter τ value log h = true)
    (second : eligibleAt witness filter τ' value log h = true) : τ = τ' := by
  obtain ⟨-, -, w, hw, rfl, -⟩ := (eligibleAt_iff witness filter τ value log h).mp first
  obtain ⟨-, -, w', hw', rfl, -⟩ := (eligibleAt_iff witness filter τ' value log h).mp second
  rw [hw] at hw'
  cases hw'
  rfl

/-- An eligible target is the witness target. -/
theorem eligibleAt_target (τ : Target budget) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : History source KemSK) (eligible : eligibleAt witness filter τ value log h = true) :
    ∃ w, witness value log h = some w ∧ w.target = τ := by
  obtain ⟨-, -, w, hw, rfl, -⟩ := (eligibleAt_iff witness filter τ value log h).mp eligible
  exact ⟨w, hw, rfl⟩

open Classical in
/-- The record event is the per-target event at the witness target, and false without a witness. -/
theorem record_eq (winning : Bool) (value : Value × RegistrationNativeLedger.State) (log : Log)
    (h : History source KemSK) :
    record witness filter guess winning value log h =
      match witness value log h with
      | none => false
      | some w => (if winning then winningAt witness filter guess w.target else eligibleAt witness filter w.target)
          value log h := by
  have pick : ∀ τ, (if winning then winningAt witness filter guess τ else eligibleAt witness filter τ) value log h = true →
      ∃ w, witness value log h = some w ∧ w.target = τ := by
    intro τ hτ
    cases winning
    · exact eligibleAt_target witness filter τ value log h hτ
    · exact eligibleAt_target witness filter τ value log h (winningAt_eligibleAt witness filter guess τ value log h hτ)
  unfold record
  rcases hw : witness value log h with _ | w
  · rw [decide_eq_false_iff_not]
    rintro ⟨τ, hτ⟩
    obtain ⟨w, hw', -⟩ := pick τ hτ
    rw [hw] at hw'
    cases hw'
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨τ, hτ⟩
      obtain ⟨w', hw', rfl⟩ := pick τ hτ
      rw [hw] at hw'
      cases hw'
      exact hτ
    · exact fun hτ => ⟨w.target, hτ⟩

end events

open Classical in
/-- A ledger state whose admitted-test counter differs from one makes every target ineligible. -/
theorem eligibleAt_count (witness : WitnessFn budget source KemSK Value Log)
    (filter : RegistrationNativeLorEvents.Filter Value) (τ : Target budget)
    (value : Value × RegistrationNativeLedger.State) (log : Log) (h : History source KemSK) (k : Nat)
    (counted : value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.count = some k) (other : k ≠ 1) :
    eligibleAt witness filter τ value log h = false := by
  rw [Bool.eq_false_iff, ne_eq, eligibleAt_iff]
  rintro ⟨-, single, -⟩
  rw [SingleTest, counted] at single
  exact other (Option.some_injective _ single)

/-- One read changes structural freshness only when it returned a value at a disallowed address. -/
theorem structFresh_note (w : Witness budget) (h : History source KemSK) (request : Request)
    (reply : Option (Secret source KemSK)) :
    StructFresh w (note request reply h) ↔ StructFresh w h ∧ (reply.isSome = true → Allowed w request) := by
  simp only [StructFresh, note, List.mem_append, List.mem_singleton]
  constructor
  · intro fresh
    exact ⟨fun entry present => fresh entry (Or.inl present), fun some => fresh _ (Or.inr rfl) some⟩
  · rintro ⟨fresh, last⟩ entry (present | rfl)
    · exact fresh entry present
    · exact last

/-- One read changes freshness exactly through the structural address check and the byte check of its reply. -/
theorem fresh_note (w : Witness budget) (h : History source KemSK) (request : Request)
    (reply : Option (Secret source KemSK)) :
    Fresh w (note request reply h) ↔
      Fresh w h ∧ (reply.isSome = true → Allowed w request) ∧
        RawCtxLiveLineage.FreshValues w.blocked (recordValues reply) := by
  rw [Fresh, Fresh, structFresh_note,
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.fresh_note]
  tauto

/-- Interface queries that are not reads leave freshness unchanged. -/
theorem fresh_tick (w : Witness budget) (h : History source KemSK) : Fresh w (tick h) ↔ Fresh w h := Iff.rfl

/-- The empty read history is fresh for every witness. -/
theorem fresh_empty (w : Witness budget) (position : Nat) : Fresh w (⟨position, []⟩ : History source KemSK) := by
  refine ⟨fun entry present => ?_, fun value _ absent => ?_⟩
  · simp at present
  · simp [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known] at absent

/-- The per-class public budget: the predicate selecting public queries of class `kind`. -/
def publicKind (kind : Fin 14) :
    RegistrationNativePlatformPublicAdapterInterface.FullSpec.Domain ⊕ Request → Bool
  | .inl query => decide (RegistrationNativeInterface.queryClass
      (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = kind)
  | .inr _ => false

/-- Live resources: the original per-class `Respects` budget on the public part plus at most `qRead` live reads. -/
def LiveRespects (mode : Mode) (budget : Budget) (qRead : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source)
      (KemSK := KemSK) mode) Value) : Prop :=
  (∀ kind, work.IsQueryBoundP (fun query => publicKind kind query = true) (budget.cap kind)) ∧
    work.IsQueryBoundP (fun query => query.isRight = true) qRead

private theorem never_bound {ι α : Type} {spec : OracleSpec ι} (oa : OracleComp spec α) (n : Nat) :
    oa.IsQueryBoundP (fun _ => False) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => trivial
  | query_bind query continuation ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl not_false, fun reply => ih reply _⟩

/-- An original adversary embedded without reads respects the live budget with zero reads, so `LiveRespects` is the original resource premise extended by a read count. -/
theorem embed_respects (mode : Mode) (budget : Budget)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget work) :
    LiveRespects (source := source) (KemSK := KemSK) mode budget 0
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed (source := source)
        (KemSK := KemSK) mode) work) := by
  constructor
  · intro kind
    apply RawCtxSourceOpen.simulate_bound _
      (fun query => RegistrationNativeInterface.queryClass
        (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query) = kind) _ work _ (bounded kind)
    intro query
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed]
    rw [isQueryBoundP_query_iff]
    intro counted
    simp only [publicKind, decide_eq_true_eq] at counted
    simp [counted]
  · apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ work 0
    · exact never_bound work 0
    · intro query
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed, isQueryBoundP_query_iff]
      simp

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Session' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Session
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.instFintypeDirection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.instFintypeDirection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Target' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Target
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.instFintypeTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.instFintypeTarget
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Allowed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.WitnessFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.WitnessFn
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_unique
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_target
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.record_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.record_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_count
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.structFresh_note' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.structFresh_note
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_note' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_note
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_tick
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.fresh_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.publicKind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.embed_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents.embed_respects
