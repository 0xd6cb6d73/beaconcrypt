-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadServerPost
/-! The current initial-record client performs the actual fallible prefix join before one ordinary selected seal and the actual stateful writer. Selected nonce refusal is a separate outer stop; native rejection, failure and divergence remain native results. Its pre-seal descriptor is computed from literal source resumes at a fixed placeholder key. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
variable {P E : Type}
abbrev Result := Option (RustM RegistrationServerRecordExecutor.Result)

noncomputable def prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) Result) : StateT P (OracleComp Spec) Result := fun before =>
  match plaintext with
  | .Single bytes => (next bytes).run before
  | .Prefixed header application => do
    let allocated ← simulateQ PqxdhServerAuthCtxAmbient.coin
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before)
    match allocated.1 with
    | .fail error => pure (some (.fail error), allocated.2)
    | .div => pure (some .div, allocated.2)
    | .ok none => pure (some (.ok (.Err previous)), allocated.2)
    | .ok (some bytes) => (next bytes).run allocated.2

noncomputable def fromPost
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (post : Post) (placeholder : ratchet.RatchetMaterial) (nonce : CtxNonce) : StateT P (OracleComp Spec) Result :=
  prepare allocation post.state.candidate.previous_state
    (RegistrationNativePlatformPublicAdapterInitialPayloadSource.sealPlaintext post.context)
    (fun plaintext => RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder
      ⟨nonce, RegistrationNativePlatformPublicAdapterInitialPayloadCtx.context (post.pending placeholder), TranscriptAuthParts.absSlice plaintext⟩)

noncomputable def record
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) : StateT P (OracleComp Spec) Result :=
  match RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | .fail error => pure (some (.fail error))
  | .div => pure (some .div)
  | .ok (.Err previous) => pure (some (.ok (.Err previous)))
  | .ok (.Ok post) => fromPost allocation writer post placeholder nonce

/-- Actual prefix allocation and copying add no selected seals; all native failure/refusal branches preserve the continuation allowance. -/
theorem prepare_seal_bound
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) Result)
    (bounded : ∀ bytes state, ((next bytes).run state).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) 1) (before : P) :
    ((prepare allocation previous plaintext next).run before).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) 1 := by
  cases plaintext with
  | Single bytes => exact bounded bytes before
  | Prefixed header application =>
    change (simulateQ PqxdhServerAuthCtxAmbient.coin _ >>= _ : OracleComp Spec (Result × P)).IsQueryBoundP _ _
    have free := (PqxdhServerAuthCtxAmbient.coin_other
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before)).2.1
    apply (isQueryBoundP_bind free (m := 1) ?_).mono (by omega)
    rintro ⟨reply, after⟩ _
    cases reply with
    | fail error | div => exact isQueryBoundP_pure _ _ _
    | ok optional => cases optional with
      | none => exact isQueryBoundP_pure _ _ _
      | some bytes => exact bounded bytes after

/-- Prefix allocation and copying do not call the selected opening oracle. -/
theorem prepare_raw_bound
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) Result)
    (bounded : ∀ bytes state, ((next bytes).run state).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) 0) (before : P) :
    ((prepare allocation previous plaintext next).run before).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) 0 := by
  cases plaintext with
  | Single bytes => exact bounded bytes before
  | Prefixed header application =>
    change (simulateQ PqxdhServerAuthCtxAmbient.coin _ >>= _ : OracleComp Spec (Result × P)).IsQueryBoundP _ _
    have free := (PqxdhServerAuthCtxAmbient.coin_other
      (((AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run).run before)).2.2
    apply (isQueryBoundP_bind free (m := 0) ?_).mono (by omega)
    rintro ⟨reply, after⟩ _
    cases reply with
    | fail error | div => exact isQueryBoundP_pure _ _ _
    | ok optional => cases optional with
      | none => exact isQueryBoundP_pure _ _ _
      | some bytes => exact bounded bytes after

/-- Each actual initial-record client attempts at most one selected seal, even when allocation, source admission or the writer fails. -/
theorem record_seal_bound
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((record allocation writer initial placeholder nonce seed).run before).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxQueryBounds.SourceSeal) 1 := by
  unfold record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok reply => cases reply with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok post =>
      apply prepare_seal_bound
      intro plaintext state
      exact RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_seal_bound writer post placeholder _ state

/-- Initial-record construction has no selected opening queries; its registration seal has its own explicit bill. -/
theorem record_raw_bound
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((record allocation writer initial placeholder nonce seed).run before).IsQueryBoundP
      (AdaptiveCtxDynamicKnownBounds.TargetClass AdaptiveCtxReceive.IsRawQuery) 0 := by
  unfold record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok reply => cases reply with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok post =>
      apply prepare_raw_bound
      intro plaintext state
      exact RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client_raw_bound writer post placeholder _ state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare_raw_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record_seal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record_seal_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record_raw_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record_raw_bound
