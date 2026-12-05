-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient
/-! The actual fallible prefix join precedes the selected initial seal. Its original allocator coin work preserves selected histories, so the local unused-nonce fact survives until the one seal. The full source ledger, platform state and cache remain exact through failures and the stateful writer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project
open RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter (State View ctx realEffects)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageSealLedger (external publicProject external_full)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate evaluate_hom)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
variable {n : Nat} {P E : Type}
abbrev Result := Option (RustM RegistrationServerRecordExecutor.Result)

noncomputable def realPrepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) Result) :
    StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) Result :=
  match plaintext with
  | .Single bytes => next bytes
  | .Prefixed header application => do
    let allocated ← RegistrationNativePlatformEffectCompiler.compile
      (AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
    match allocated with
    | .fail error => pure (some (.fail error))
    | .div => pure (some .div)
    | .ok none => pure (some (.ok (.Err previous)))
    | .ok (some bytes) => next bytes

/-- The source prefix join preserves the local selected nonce fact and every actual external allocator effect before the next source stage. -/
theorem prepare_source
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest) (nonce : CtxNonce)
    (next : Slice U8 → StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) Result)
    (actualNext : Slice U8 → StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) Result)
    (correct : ∀ bytes state, nonce ∉ state.2.2.selected.1.usedNonces →
      Prod.map id publicProject <$> (evaluate (ctx decode crypto key) (next bytes)).run state =
        (evaluate realEffects (actualNext bytes)).run (publicProject state))
    (before : P × State n) (fresh : nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$> (evaluate (ctx decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next)).run before =
      (evaluate realEffects (realPrepare allocation previous plaintext actualNext)).run (publicProject before) := by
  cases plaintext with
  | Single bytes => exact correct bytes before fresh
  | Prefixed header application =>
    have repacked : RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous
        (.Prefixed header application) next =
        (do let allocated ← external (AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
            match allocated with
            | .fail error => pure (some (.fail error))
            | .div => pure (some .div)
            | .ok none => pure (some (.ok (.Err previous)))
            | .ok (some bytes) => next bytes) := by
      funext prior
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare, external,
        StateT.run, StateT.monad_bind_def, StateT.bind]
      apply bind_congr
      rintro ⟨reply, after⟩
      cases reply with
      | fail error | div => rfl
      | ok optional => cases optional <;> rfl
    rw [repacked]
    unfold realPrepare
    rw [(evaluate_hom _).map_bind, (evaluate_hom _).map_bind]
    simp only [StateT.run_bind, map_bind]
    rw [external_full]
    simp only [bind_map_left]
    apply bind_congr
    intro result
    cases result.1 with
    | fail error | div =>
      simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, Prod.map, id_eq, publicProject,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project]
    | ok optional => cases optional with
      | none =>
        simp only [(evaluate_hom _).map_pure, StateT.run_pure, map_pure, Prod.map, id_eq, publicProject,
          RegistrationNativePlatformPublicAdapterInitialPayloadStageLedgerInterpreter.project]
      | some bytes =>
        exact correct bytes (result.2.1, (result.2.2.1, { before.2.2 with cache := result.2.2.2 })) fresh

noncomputable def realFromPost
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) :
    StateT P (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) Result :=
  realPrepare allocation post.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext post.context)
    (fun plaintext => RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.realClient crypto key writer post placeholder
      ⟨nonce, RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder), TranscriptAuthParts.absSlice plaintext⟩)

/-- The whole actual post-material record client, including prefix allocation failure and the source writer, retains its exact World bill and platform/cache state at an initially unused nonce. -/
theorem from_post_source
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce)
    (before : P × State n) (fresh : nonce ∉ before.2.2.selected.1.usedNonces) :
    Prod.map id publicProject <$> (evaluate (ctx decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost allocation writer post placeholder nonce)).run before =
      (evaluate realEffects (realFromPost crypto key allocation writer post placeholder nonce)).run (publicProject before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.fromPost realFromPost
  apply prepare_source decode crypto key allocation post.state.candidate.previous_state _ nonce _ _ _ before fresh
  intro bytes state unused
  exact RegistrationNativePlatformPublicAdapterInitialPayloadStageSealClient.client_source decode crypto key writer post placeholder _ state unused

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.prepare_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.prepare_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.from_post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordClient.from_post_source
