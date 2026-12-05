-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins
/-! Actual selected initial-record coins come only from the original prefix allocator and source writer. The selected sealing request itself adds no public coin. Every allocator or writer failure and all native continuations retain their full platform state; an explicit selected nonce stop remains separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadCtx (Post)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {P E A B : Type}

private theorem lift_bound (action : RustM A) (next : A → RustT (StateT P ProbComp) B) (cap : Nat)
    (before : P) (bounded : ∀ value, ((next value).run.run before).IsTotalQueryBound cap) :
    (((AdapterRecordRequestMonad.liftRust action >>= next : RustT (StateT P ProbComp) B).run).run before).IsTotalQueryBound cap := by
  cases action <;> simp only [RustT.run_bind, RustT.run_liftRust, StateT.run_pure, pure_bind]
  · exact bounded _
  all_goals trivial

private theorem rust_bind_bound (work : RustT (StateT P ProbComp) A) (next : A → RustT (StateT P ProbComp) B)
    (qFirst qNext : Nat) (first : ∀ before, (work.run.run before).IsTotalQueryBound qFirst)
    (later : ∀ value before, ((next value).run.run before).IsTotalQueryBound qNext) (before : P) :
    (((work >>= next).run).run before).IsTotalQueryBound (qFirst + qNext) := by
  simp only [RustT.run_bind, StateT.run_bind]
  apply isTotalQueryBound_bind (first before)
  rintro ⟨answer, after⟩
  cases answer with
  | ok value => exact later value after
  | fail error | div => trivial

/-- Literal fixed-two prefix joining reaches at most its one actual allocation sampler, including every length and allocation rejection. -/
theorem join
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (cap : Nat) (bounded : ∀ vector amount before, ((allocation vector amount).run before).IsTotalQueryBound cap)
    (first second : Slice U8) (before : P) :
    (((AdapterSealJoinBytes.join allocation first second).run).run before).IsTotalQueryBound cap := by
  unfold AdapterSealJoinBytes.join AdapterSealJoinRequestExtraction.join
  simp only [AdapterSealJoinRequestMonad.Lifted.index, AdapterSealJoinRequestMonad.Lifted.len,
    AdapterSealJoinRequestMonad.Lifted.checkedAdd, AdapterSealJoinRequestMonad.Lifted.branch,
    AdapterSealJoinRequestMonad.Lifted.fromResidual, AdapterSealJoinRequestMonad.Lifted.new,
    AdapterSealJoinRequestMonad.Lifted.resultOk, AdapterSealJoinRequestMonad.Lifted.extend]
  repeat' first
    | apply lift_bound; intro value
    | split
    | trivial
  apply (rust_bind_bound _ _ cap 0 ?_ ?_ before).mono (by omega)
  · intro current
    simpa only [AdapterSealJoinRequestMonad.Operations.reserve, AdapterSealJoinBytes.operations, RustT.run, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using bounded _ _ current
  · intro value current
    repeat' first
      | apply lift_bound; intro value
      | split
      | trivial

private theorem from_write
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (cap : Nat) (bounded : ∀ request before, ((writer request).run before).IsTotalQueryBound cap)
    (pending : registration.ServerRecordWrite) (before : P) :
    ((RegistrationNativePlatformServerRecord.fromWrite writer pending).run before).IsTotalQueryBound cap := by
  unfold RegistrationNativePlatformServerRecord.fromWrite
  cases requested : pending.request with
  | fail error | div => simp only [RegistrationNativePlatformServerRecord.continueWith, StateT.run_pure]; trivial
  | ok request =>
    simpa only [RegistrationNativePlatformServerRecord.continueWith, StateT.run_bind, StateT.run_pure,
      bind_pure_comp, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using bounded request before

private theorem from_record
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (cap : Nat) (bounded : ∀ request before, ((writer request).run before).IsTotalQueryBound cap)
    (pending : registration.ServerRecordAead) (record : CtxRomRecord) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord writer pending record).run before).IsTotalQueryBound cap := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadCtx.fromRecord
  split
  · simp only [StateT.run_pure]; trivial
  · exact from_write writer cap bounded _ before

/-- The selected seal adds no public coin before the actual writer; every optional source response preserves the writer's individual allowance. -/
theorem seal_client
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (cap : Nat) (bounded : ∀ request before, ((writer request).run before).IsTotalQueryBound cap)
    (post : Post) (placeholder : ratchet.RatchetMaterial) (input : CtxSealInput) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client writer post placeholder input).run before).IsQueryBoundP UniformRoute cap := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.client
    RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.sealCall
  change ((Spec.query (.inl (.inl (.inr (.inr input)))) >>= _) : OracleComp Spec _).IsQueryBoundP _ _
  rw [isQueryBoundP_query_bind_iff]
  constructor
  · simp only [UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, not_false_eq_true, true_or]
  · intro reply
    simp only [UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, ite_false]
    cases reply with
    | none => exact isQueryBoundP_pure _ _ _
    | some sealed =>
      apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.forwarded
      simpa only [IsTotalQueryBound, isQueryBound_map_iff] using from_record writer cap bounded (post.pending placeholder) sealed before

/-- Actual fallible prefix preparation adds only its reached allocation allowance and retains every native branch. -/
theorem prepare
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (qAllocate : Nat) (allocationBound : ∀ vector amount before, ((allocation vector amount).run before).IsTotalQueryBound qAllocate)
    (previous : pqxdh.ServerState) (plaintext : record_effects.SealPlaintextRequest)
    (next : Slice U8 → StateT P (OracleComp Spec) RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.Result)
    (qNext : Nat) (bounded : ∀ bytes state, ((next bytes).run state).IsQueryBoundP UniformRoute qNext) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.prepare allocation previous plaintext next).run before).IsQueryBoundP UniformRoute (qAllocate + qNext) := by
  cases plaintext with
  | Single bytes => exact (bounded bytes before).mono (by omega)
  | Prefixed header application =>
    change (simulateQ PqxdhServerAuthCtxAmbient.coin _ >>= _ : OracleComp Spec _).IsQueryBoundP _ _
    apply isQueryBoundP_bind (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.forwarded _ qAllocate
      (join allocation qAllocate allocationBound _ _ before))
    rintro ⟨reply, after⟩ _
    cases reply with
    | fail error | div => exact isQueryBoundP_pure _ _ _
    | ok optional => cases optional with
      | none => exact isQueryBoundP_pure _ _ _
      | some bytes => exact bounded bytes after

/-- The complete actual initial record uses only its individual prefix allocation and record-writer coin budgets; the selected nonce stop adds none. -/
theorem record
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (writer : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (qAllocate qWrite : Nat)
    (allocationBound : ∀ vector amount before, ((allocation vector amount).run before).IsTotalQueryBound qAllocate)
    (writerBound : ∀ request before, ((writer request).run before).IsTotalQueryBound qWrite)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (placeholder : ratchet.RatchetMaterial)
    (nonce : CtxNonce) (seed : PqxdhRecordLiftSeed.Seed) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record allocation writer initial placeholder nonce seed).run before).IsQueryBoundP UniformRoute (qAllocate + qWrite) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadRecordClient.record
  cases RegistrationNativePlatformPublicAdapterInitialPayloadServerPost.post initial nonce seed with
  | fail error | div => exact isQueryBoundP_pure _ _ _
  | ok reply => cases reply with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok post =>
      apply prepare allocation qAllocate allocationBound
      intro plaintext state
      exact seal_client writer qWrite writerBound post placeholder _ state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.seal_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.seal_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecordUniform.record
