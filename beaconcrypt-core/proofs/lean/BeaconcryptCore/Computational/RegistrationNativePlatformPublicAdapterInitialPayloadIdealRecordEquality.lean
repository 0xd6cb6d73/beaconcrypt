-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin
/-! Equal-length application replacement in the complete public ideal initial record keeps the literal source writer and platform poststate. The source-generated assigned-ID prefix and actual initializer resumes supply the required public view, rather than a caller plaintext equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality
open BeaconcryptCore.Refinement
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost (application)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal (client prepare joinedView)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Public)
variable {P E : Type}

/-- Replacing both private application copies leaves the actual CTX associated data, sequence and sender unchanged. -/
theorem context_application (post : Post) (bytes : Slice U8) (placeholder : ratchet.RatchetMaterial) :
    RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context ((application post bytes).pending placeholder) =
      RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder) := rfl

/-- The complete actual post-seal writer has the same public ideal continuation for equal-length private alternatives, retaining every P/Rust outcome. -/
theorem client_application
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) (context : CtxRecordContext)
    (payload : Nat × Pqxdh.Bytes) (left right : Slice U8) (same : left.length = right.length) (before : P) :
    client writer (application post left) placeholder nonce context payload before =
      client writer (application post right) placeholder nonce context payload before := by
  unfold client
  apply bind_congr
  intro sealed
  cases sealed with
  | none => rfl
  | some record =>
    have written := congrArg (fun work => work.run before)
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPost.record_source writer post placeholder record left right same)
    exact congrArg (fun work => simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.coins
      ((fun result => (some result.1,result.2)) <$> work)) written

/-- Once its actual two private source fields agree, application replacement is exactly the original Post. -/
theorem application_self (post : Post) (bytes : Slice U8)
    (state : post.state.application = bytes) (context : post.context.plaintext = bytes) : application post bytes = post := by
  rcases post with ⟨stateValue,advanced,contextValue,logical,sequence⟩
  cases stateValue
  cases contextValue
  dsimp only at state context
  cases state
  cases context
  rfl

/-- The complete prefix join and selected writer have equal public ideal ASTs at equal application lengths, including pre-allocation overflow and all native failures. -/
theorem prefix_application
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) (context : CtxRecordContext)
    (header : Std.Array U8 8#usize) (left right : Slice U8) (same : left.length = right.length) (before : P) :
    prepare allocation post.state.candidate.previous_state (.Prefixed header left)
      (client writer (application post left) placeholder nonce context) before =
    prepare allocation post.state.candidate.previous_state (.Prefixed header right)
      (client writer (application post right) placeholder nonce context) before := by
  have joined := RegistrationNativePlatformPublicAdapterInitialPayloadIdealJoin.join_slice_source allocation header.to_slice left right
    (by simp) same before
  change joinedView <$> ((AdapterSealJoinBytes.join allocation header.to_slice left).run).run before =
    joinedView <$> ((AdapterSealJoinBytes.join allocation header.to_slice right).run).run before at joined
  change (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.coins
      (joinedView <$> ((AdapterSealJoinBytes.join allocation header.to_slice left).run).run before) >>= _) =
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.coins
      (joinedView <$> ((AdapterSealJoinBytes.join allocation header.to_slice right).run).run before) >>= _)
  apply congrArg₂ (fun (draw : OracleComp Public (RustM (Option (Nat × Pqxdh.Bytes)) × P))
    (next : (RustM (Option (Nat × Pqxdh.Bytes)) × P) → OracleComp Public (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result × P)) => draw >>= next)
  · exact congrArg (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.coins) joined
  · funext allocated
    rcases allocated with ⟨reply,after⟩
    cases reply with
    | fail error | div => rfl
    | ok optional => cases optional with
      | none => rfl
      | some payload => exact client_application writer post placeholder nonce context payload left right same after

/-- The whole actual post-material record has the same public ideal AST after equal-length application replacement; the source prefix shape is kept explicit locally. -/
theorem fromPost_application
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce)
    (header : Std.Array U8 8#usize) (prefixed : post.context.prefix = .Some header)
    (left right : Slice U8) (same : left.length = right.length) (before : P) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile
      ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer (application post left) placeholder nonce).run before)
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.fromPost_safe allocation writer (application post left) placeholder nonce before) =
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.compile
      ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer (application post right) placeholder nonce).run before)
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.fromPost_safe allocation writer (application post right) placeholder nonce before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.fromPost_source,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.fromPost_source,
    context_application, context_application]
  simpa only [application, RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext, prefixed] using
    prefix_application allocation writer post placeholder nonce
      (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder)) header left right same before

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post
  RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record
set_option backward.isDefEq.respectTransparency true

/-- The actual initializer resumes derive the prefix and both private copies internally; the complete original initial record has identical public ideal ASTs for equal-length alternatives, with no capacity, success or supplied Post premise. -/
theorem record_application
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (right : Slice U8) (same : initial.application.length = right.length)
    (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record allocation writer initial placeholder nonce seed before =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler.record allocation writer {initial with application := right} placeholder nonce seed before := by
  obtain ⟨post,header,leftRun,_headerBytes,state,plaintext,prefixed⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.post_context initial nonce seed
  have rightRun : RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post {initial with application := right} nonce seed =
      .ok (.Ok (application post right)) := by
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadIdealInitial.post_application initial right same, leftRun]
    rfl
  have unchanged := application_self post initial.application state plaintext
  have leftSource := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.record_source allocation writer initial placeholder nonce seed before post leftRun
  have rightSource := RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordNormal.record_source allocation writer {initial with application := right} placeholder nonce seed before (application post right) rightRun
  have middle := prefix_application allocation writer post placeholder nonce
    (RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder)) header initial.application right same before
  apply leftSource.trans
  apply Eq.trans _ rightSource.symm
  rw [unchanged] at middle
  rw [context_application]
  have leftPlain : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext post.context = .Prefixed header initial.application := by
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext
    rw [prefixed, plaintext]
  have rightPlain : RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext (application post right).context = .Prefixed header right := by
    change (match post.context.prefix with
      | .None => record_effects.SealPlaintextRequest.Single right
      | .Some bound => .Prefixed bound right) = _
    rw [prefixed]
  rw [leftPlain, rightPlain]
  exact middle

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.context_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.context_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.client_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.client_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.application_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.application_self

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.prefix_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.prefix_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.fromPost_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.fromPost_application

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.record_application' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordEquality.record_application
