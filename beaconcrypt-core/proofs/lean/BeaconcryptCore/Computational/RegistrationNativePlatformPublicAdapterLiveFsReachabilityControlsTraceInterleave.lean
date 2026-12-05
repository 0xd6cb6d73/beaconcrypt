-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave
/-! Splitting the read interleaving of the record reachability control adversary at client binds (S2 of the live forward-secrecy non-vacuity controls). The control adversary inserts indexed live reads before each original public query and at the return boundary, counting original queries from a cursor. `interleaveCount` is the same insertion without the return-boundary reads, returning the advanced cursor. The read interleaving of a program is its counted interleaving followed by the return-boundary reads, and the counted interleaving of a bind is the counted interleaving of the first part followed by that of the continuation at the advanced cursor. If every original query of a program satisfies a predicate, every query of its counted interleaving is an inserted read or satisfies it. A stateful simulation keeps a state predicate along any program whose queries all satisfy a predicate for which every handler step keeps the state predicate. These are program identities and generic invariant laws only. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request
private abbrev ReadSpec := RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec control Unit
variable {I : Type} {base : OracleSpec I} {A B : Type}
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadSequence (emitReads)
open RegistrationNativePlatformPublicAdapterRecordReachabilityReadInterleave (interleave)

/-- Read insertion before each original query, without the return-boundary reads, returning the value and the advanced cursor. -/
def interleaveCount (beforeQuery : Nat → List Request) (work : OracleComp base A) : Nat → OracleComp (base + ReadSpec) (A × Nat) :=
  OracleComp.construct (C := fun _ => Nat → OracleComp (base + ReadSpec) (A × Nat))
    (fun value cursor => pure (value, cursor))
    (fun query _ recurse cursor => do
      let _ ← emitReads (beforeQuery cursor)
      let reply ← (base + ReadSpec).query (.inl query)
      recurse reply (cursor + 1)) work

/-- A pure program inserts nothing before its return. -/
theorem count_pure (beforeQuery : Nat → List Request) (value : A) (cursor : Nat) :
    interleaveCount beforeQuery (pure value : OracleComp base A) cursor = pure (value, cursor) := rfl

/-- An original query is preceded by the reads at its cursor, and the continuation runs at the next cursor. -/
theorem count_query_bind (beforeQuery : Nat → List Request) (query : I) (next : base.Range query → OracleComp base A)
    (cursor : Nat) :
    interleaveCount beforeQuery (liftM (base.query query) >>= next) cursor = (do
      let _ ← emitReads (beforeQuery cursor)
      let reply ← (base + ReadSpec).query (.inl query)
      interleaveCount beforeQuery (next reply) (cursor + 1)) := rfl

/-- A single original query is preceded by the reads at its cursor and returns its reply with the next cursor. -/
theorem count_query (beforeQuery : Nat → List Request) (query : I) (cursor : Nat) :
    interleaveCount beforeQuery (liftM (base.query query) : OracleComp base (base.Range query)) cursor = (do
      let _ ← emitReads (beforeQuery cursor)
      let reply ← (base + ReadSpec).query (.inl query)
      pure (reply, cursor + 1)) := by
  have single := count_query_bind (base := base) (A := base.Range query) beforeQuery query (fun reply => pure reply) cursor
  simpa only [bind_pure, count_pure] using single

/-- The read interleaving is the counted interleaving followed by the return-boundary reads. -/
theorem interleave_count (beforeQuery atReturn : Nat → List Request) (work : OracleComp base A) (cursor : Nat) :
    interleave beforeQuery atReturn work cursor = (do
      let counted ← interleaveCount beforeQuery work cursor
      let _ ← emitReads (atReturn counted.2)
      pure counted.1) := by
  induction work using OracleComp.inductionOn generalizing cursor with
  | pure value =>
      simp only [interleave, OracleComp.construct_pure, count_pure, pure_bind]
  | query_bind query next ih =>
      rw [count_query_bind]
      simp only [interleave, OracleComp.construct_query_bind, bind_assoc]
      congr 1
      funext _
      congr 1
      funext reply
      exact ih reply (cursor + 1)

/-- The counted interleaving of a bind is the counted interleaving of the first part followed by that of the continuation at the advanced cursor. -/
theorem count_bind (beforeQuery : Nat → List Request) (first : OracleComp base A) (next : A → OracleComp base B)
    (cursor : Nat) :
    interleaveCount beforeQuery (first >>= next) cursor = (do
      let counted ← interleaveCount beforeQuery first cursor
      interleaveCount beforeQuery (next counted.1) counted.2) := by
  induction first using OracleComp.inductionOn generalizing cursor with
  | pure value =>
      simp only [pure_bind, count_pure]
  | query_bind query rest ih =>
      rw [bind_assoc, count_query_bind, count_query_bind]
      simp only [bind_assoc]
      congr 1
      funext _
      congr 1
      funext reply
      exact ih reply (cursor + 1)

/-- The query predicate of the read extension: an original query satisfies `allowed`, and inserted reads are unconstrained. -/
def Lifted (allowed : I → Prop) : I ⊕ Request → Prop
  | .inl query => allowed query
  | .inr _ => True

/-- Inserted reads satisfy every lifted predicate. -/
theorem emitReads_lifted (allowed : I → Prop) (requests : List Request) :
    AllQueriesSatisfy (emitReads (base := base) requests) (Lifted allowed) := by
  induction requests with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons request rest ih =>
      exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, fun _ => ih⟩

/-- If every original query satisfies `allowed`, every query of the counted interleaving satisfies the lifted predicate. -/
theorem count_lifted (allowed : I → Prop) (beforeQuery : Nat → List Request) (work : OracleComp base A)
    (safe : AllQueriesSatisfy work allowed) (cursor : Nat) :
    AllQueriesSatisfy (interleaveCount beforeQuery work cursor) (Lifted allowed) := by
  induction work using OracleComp.inductionOn generalizing cursor with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      obtain ⟨here, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      rw [count_query_bind]
      exact allQueriesSatisfy_bind (emitReads_lifted allowed _) fun _ =>
        (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨here, fun reply => ih reply (later reply) (cursor + 1)⟩

/-- A stateful simulation keeps a state predicate along a program whose queries all satisfy `allowed`, if every handler step on an allowed query keeps it. -/
theorem keep_of_allowed {J σ : Type} {spec : OracleSpec J} (impl : QueryImpl spec (StateT σ ProbComp))
    (allowed : J → Prop) (keeps : σ → Prop)
    (step : ∀ query, allowed query → ∀ before, keeps before → ∀ result ∈ support ((impl query).run before), keeps result.2)
    (work : OracleComp spec A) (safe : AllQueriesSatisfy work allowed) (before : σ) (held : keeps before) :
    ∀ result ∈ support ((simulateQ impl work).run before), keeps result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      intro result supported
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      exact held
  | query_bind query next ih =>
      obtain ⟨here, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      intro result supported
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self,
        StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨middle, called, rest⟩ := supported
      exact ih middle.1 (later middle.1) middle.2 (step query here before held middle called) result rest

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.interleaveCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.interleaveCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_query_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_query_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.interleave_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.interleave_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.Lifted' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.Lifted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.emitReads_lifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.emitReads_lifted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_lifted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.count_lifted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.keep_of_allowed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTraceInterleave.keep_of_allowed
