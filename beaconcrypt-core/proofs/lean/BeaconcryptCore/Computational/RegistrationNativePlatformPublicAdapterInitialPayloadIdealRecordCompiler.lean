-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient
/-! The actual initial record's coin/hash/seal-only query tree is retyped to the existing public ideal interface. Impossible raw/known nodes are eliminated using the internally proved source certificate; no replacement reply or whole-client equation is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler
open CtxRomAuth AdaptiveCtxReceive
variable {A B P E : Type}
abbrev Source := AdaptiveCtxDynamicKnownKeys.Spec
abbrev Public := RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec

def Allowed : Source.Domain → Prop
  | .inl (.inl _) => True
  | _ => False

abbrev Spec : OracleSpec {query : Source.Domain // Allowed query} := fun query => Source.Range query.val

def publicQuery : QueryImpl Spec (OracleComp Public)
  | ⟨.inl (.inl (.inl coin)), _⟩ => Public.query (.coin coin)
  | ⟨.inl (.inl (.inr (.inl hash))), _⟩ => Public.query (.hash hash)
  | ⟨.inl (.inl (.inr (.inr input))), _⟩ => Public.query
      (.sealRecord input.nonce input.context (RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.payloadView input.plaintext))
  | ⟨.inl (.inr _), allowed⟩ => False.elim allowed
  | ⟨.inr _, allowed⟩ => False.elim allowed

def receiveQuery : QueryImpl Spec (OracleComp ReceiveSpec)
  | ⟨.inl (.inl query), _⟩ => ReceiveSpec.query (.inl query)
  | ⟨.inl (.inr _), allowed⟩ => False.elim allowed
  | ⟨.inr _, allowed⟩ => False.elim allowed

noncomputable def restrict : (work : OracleComp Source A) → AllQueriesSatisfy work Allowed → OracleComp Spec A
  | .pure value, _ => pure value
  | .queryBind query next, allowed => do
    let reply ← Spec.query ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1⟩
    restrict (next reply) (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)

noncomputable def compile (work : OracleComp Source A) (allowed : AllQueriesSatisfy work Allowed) : OracleComp Public A :=
  simulateQ publicQuery (restrict work allowed)

noncomputable def receive (work : OracleComp Source A) (allowed : AllQueriesSatisfy work Allowed) : OracleComp ReceiveSpec A :=
  simulateQ receiveQuery (restrict work allowed)

/-- Original source sequencing is retained by the public ideal retyping. -/
theorem compile_bind (work : OracleComp Source A) (next : A → OracleComp Source B)
    (first : AllQueriesSatisfy work Allowed) (later : ∀ value, AllQueriesSatisfy (next value) Allowed) :
    compile (work >>= next) (allQueriesSatisfy_bind first later) =
      compile work first >>= fun value => compile (next value) (later value) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query tail ih =>
    change (do
      let reply ← publicQuery ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1⟩
      compile (tail reply >>= next) _) = _
    rw [show compile (liftM (Source.query query) >>= tail) first = (do
      let reply ← publicQuery ⟨query, ((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1⟩
      compile (tail reply) _) from rfl]
    rw [bind_assoc]
    exact bind_congr fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp first).2 reply)

/-- A proved source AST equality transports its internally constructed request certificate. -/
theorem compile_congr {left right : OracleComp Source A} (same : left = right)
    (first : AllQueriesSatisfy left Allowed) (second : AllQueriesSatisfy right Allowed) :
    compile left first = compile right second := by
  cases same
  rfl

/-- A retained source query is exactly its public ideal request. -/
theorem compile_query (query : Source.Domain) (allowed : Allowed query) :
    compile (liftM (Source.query query)) ((allQueriesSatisfy_query_iff _ _).mpr allowed) = publicQuery ⟨query,allowed⟩ := by
  change (publicQuery ⟨query,allowed⟩ >>= pure) = _
  exact bind_pure _

/-- Every retained source query has exactly its ordinary-random public quotient and original stateful hash/coin effects. -/
theorem query_source (decode : RawDecoder) (query : Spec.Domain) (before : ReceiveState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) (receiveQuery query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode) (publicQuery query)).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project before) := by
  rcases query with ⟨((coin | (hash | input)) | raw) | known, allowed⟩
  · simpa only [receiveQuery, publicQuery, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.command,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.reply] using
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source decode (.inl (.inl coin)) before
  · simpa only [receiveQuery, publicQuery, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.command,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.reply] using
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source decode (.inl (.inr (.inl hash))) before
  · simpa only [receiveQuery, publicQuery, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.command,
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.reply] using
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source decode (.inl (.inr (.inr input))) before
  · exact False.elim allowed
  · exact False.elim allowed

/-- The complete admitted actual source tree has its exact public ideal quotient, preserving all original probabilities and terminal states. -/
theorem program_source (decode : RawDecoder) (work : OracleComp Source A)
    (allowed : AllQueriesSatisfy work Allowed) (before : ReceiveState) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) (receive work allowed)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode) (compile work allowed)).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project before) := by
  simpa only [compile, receive, QueryImpl.simulateQ_compose] using
    OracleComp.map_run_simulateQ_eq_of_query_map_eq
      (PqxdhRecordLiftCtxRandom.randomReplayImpl decode ∘ₛ receiveQuery)
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode ∘ₛ publicQuery)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project
      (query_source decode) (restrict work allowed) before

theorem coin_safe (work : ProbComp A) : AllQueriesSatisfy (simulateQ PqxdhServerAuthCtxAmbient.coin work) Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, PqxdhServerAuthCtxAmbient.coin]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) ih

theorem client_safe
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post) (placeholder : ratchet.RatchetMaterial)
    (input : CtxSealInput) (before : P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run before) Allowed := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client, StateT.run]
  apply allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial)
  intro sealed
  cases sealed with
  | none => trivial
  | some record => exact coin_safe _

theorem prepare_safe
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Source) RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result)
    (safe : ∀ bytes before, AllQueriesSatisfy ((next bytes).run before) Allowed) (before : P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next).run before) Allowed := by
  cases plaintext with
  | Single bytes => exact safe bytes before
  | Prefixed header application =>
    apply allQueriesSatisfy_bind (coin_safe _)
    intro allocated
    cases allocated.1 with
    | fail error | div => trivial
    | ok optional => cases optional with
      | none => trivial
      | some bytes => exact safe bytes allocated.2

/-- The actual complete post-material record path has the same closed source query certificate. -/
theorem fromPost_safe
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : RegistrationNativePlatformPublicAdapterInitialPayloadCtx.Post) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (before : P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer post placeholder nonce).run before) Allowed :=
  prepare_safe allocation _ _ _ (fun _bytes current => client_safe writer post placeholder _ current) before

/-- The actual entire initial record contains only its original allocator/writer coins and selected seal; no opening or dynamically known-key service is admitted. -/
theorem record_safe
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before) Allowed := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => trivial
  | ok result => cases result with
    | Err previous => trivial
    | Ok post => exact prepare_safe allocation _ _ _ (fun _bytes current => client_safe writer post placeholder _ current) before

/-- The actual full initial record as a public ideal program; its query certificate is constructed internally. -/
noncomputable def record
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    OracleComp Public (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result × P) :=
  compile (A := RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result × P)
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before)
    (record_safe allocation writer initial placeholder nonce seed before)


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_query' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.coin_safe' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.coin_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.client_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.client_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.prepare_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.prepare_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.fromPost_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.fromPost_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record_safe
