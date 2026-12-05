-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler
/-! Exact public normal forms for the literal initial record retain the source prefix allocator, all writer probabilities and P poststates, native Rust failures and component nonce refusal. These equations expose only the payload quotient to the ordinary random public sealing call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Source Public Allowed compile coin_safe client_safe prepare_safe fromPost_safe)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory (payloadView)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post fromRecord)
variable {A P E : Type}

def coins : QueryImpl unifSpec (OracleComp Public) := fun query => Public.query (.coin query)

/-- The original arbitrary external sampler keeps exactly its original random draws in the public ideal AST. -/
theorem coin_source (work : ProbComp A) :
    compile (simulateQ PqxdhServerAuthCtxAmbient.coin work) (coin_safe work) = simulateQ coins work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    change (do
      let reply ← coins query
      compile (simulateQ PqxdhServerAuthCtxAmbient.coin (next reply)) _) = _
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr ih

noncomputable def client
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) (context : CtxRecordContext)
    (payload : Nat × Pqxdh.Bytes) (before : P) : OracleComp Public
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result × P) := do
  let sealed ← Public.query (.sealRecord nonce context payload)
  match sealed with
  | none => pure (none,before)
  | some record => simulateQ coins ((fun result => (some result.1,result.2)) <$>
      (fromRecord writer (post.pending placeholder) record).run before)

/-- The whole actual selected-seal/writer continuation has the public ideal AST, including nonce refusal and every native writer result. -/
theorem client_source
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) (before : P) :
    compile ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run before)
      (client_safe writer post placeholder input before) =
        client writer post placeholder input.nonce input.context (payloadView input.plaintext) before := by
  generalize_proofs safe
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall at safe ⊢
  dsimp only [StateT.run] at safe ⊢
  change compile ((liftM (Source.query (.inl (.inl (.inr (.inr input)))))) >>= _) safe = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind _ _
    ((allQueriesSatisfy_query_iff (spec := Source) (.inl (.inl (.inr (.inr input)))) Allowed).mpr trivial) (fun reply => by
      cases reply with
      | none => trivial
      | some record => exact coin_safe _)]
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_query (.inl (.inl (.inr (.inr input)))) trivial]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.publicQuery, client]
  apply bind_congr
  intro reply
  generalize_proofs allowed
  revert allowed
  cases reply with
  | none => intro _; rfl
  | some record => intro _; exact coin_source _

def joinedView (result : RustM (Option (Slice U8)) × P) :=
  ((Option.map (fun bytes : Slice U8 => payloadView (TranscriptAuthParts.absSlice bytes))) <$> result.1, result.2)

noncomputable def prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : (Nat × Pqxdh.Bytes) → P → OracleComp Public (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result × P))
    (before : P) : OracleComp Public (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result × P) :=
  match plaintext with
  | .Single bytes => next (payloadView (TranscriptAuthParts.absSlice bytes)) before
  | .Prefixed header application => do
    let allocated ← simulateQ coins (joinedView <$>
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before))
    match allocated.1 with
    | .fail error => pure (some (.fail error),allocated.2)
    | .div => pure (some .div,allocated.2)
    | .ok none => pure (some (.ok (.Err previous)),allocated.2)
    | .ok (some payload) => next payload allocated.2

/-- Complete prefix joining, selected seal and actual writer compose to this public ideal normal form, with the source sampler and poststate retained. -/
theorem fromPost_source
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) (before : P) :
    compile ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer post placeholder nonce).run before)
      (fromPost_safe allocation writer post placeholder nonce before) =
      prepare allocation post.state.candidate.previous_state
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext post.context)
        (client writer post placeholder nonce (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder))) before := by
  generalize_proofs safe
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost at safe ⊢
  cases prefixed : post.context.prefix with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, prefixed] at safe ⊢
    exact client_source writer post placeholder _ before
  | some header =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, prefixed] at safe ⊢
    change compile (simulateQ PqxdhServerAuthCtxAmbient.coin
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) post.context.plaintext).run).run before) >>= _) _ = _
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_bind _ _ (coin_safe _)
      (fun (allocated : RustM (Option (Slice U8)) × P) => by
        cases allocated.1 with
        | fail error | div => trivial
        | ok optional => cases optional with
          | none => trivial
          | some bytes => exact client_safe writer post placeholder _ allocated.2)]
    rw [coin_source]
    simp only [prepare, simulateQ_map, bind_map_left]
    apply bind_congr
    rintro ⟨reply,after⟩
    generalize_proofs allowed
    revert allowed
    cases reply with
    | fail error | div => intro _; rfl
    | ok optional => cases optional with
      | none => intro _; rfl
      | some bytes => intro _; exact client_source writer post placeholder _ after

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post
  RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record
set_option backward.isDefEq.respectTransparency true

/-- The whole original initial record follows its reached source Post into the exact public prefix/seal/writer normal form. -/
theorem record_source
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) (post : Post)
    (reached : RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed = .ok (.Ok post)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record allocation writer initial placeholder nonce seed before =
      prepare allocation post.state.candidate.previous_state
        (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext post.context)
        (client writer post placeholder nonce (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder))) before := by
  have tree : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed =
      RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer post placeholder nonce := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
    rw [reached]
  have evaluated := congrArg (fun work : StateT P (OracleComp Source) RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result => work.run before) tree
  have compiled := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile_congr evaluated
    (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record_safe allocation writer initial placeholder nonce seed before)
    (fromPost_safe allocation writer post placeholder nonce before)
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record] using
    compiled.trans (fromPost_source allocation writer post placeholder nonce before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.coin_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.coin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.fromPost_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.fromPost_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.record_source
