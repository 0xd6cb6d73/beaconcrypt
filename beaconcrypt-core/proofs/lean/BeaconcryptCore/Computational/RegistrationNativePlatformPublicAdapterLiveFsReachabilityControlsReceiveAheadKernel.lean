-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxProtocolReveals
import BeaconcryptCore.Computational.RawCtxOwnerOracle
import BeaconcryptCore.Refinement.RatchetRelativeFuture
import BeaconcryptCore.Refinement.RatchetAccessors
/-! Kernel facts for the receive-ahead negative control. A receiver whose skipped-key cache is empty, at receive counter `r`, accepts a frame with a later sequence `t` (at most 50 positions ahead) through the actual extracted receive program: the program derives every intermediate key with the same fixed KDF interpreter, asks the opening callback exactly once with the derived target material, and, whenever that callback returns a plaintext, publishes a kernel whose skipped-key cache holds every sequence strictly between `r` and `t`. The stored material for sequence `s` is the message key `s - r - 1` steps along the receiver's receive chain, read through the exact getter used by the live disclosure reads. A sender whose send chain started from the same chain at the same counter used exactly this material for its message `s`. These are statements about the actual kernel and receive program for every KDF interpreter and every opening callback; they add no premise on primitives, callbacks or runs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel

/-- One step of the receive chain under a fixed KDF interpreter. -/
noncomputable def step (execute : KdfInterpreter) (chain : RatchetChain) : RatchetChain :=
  (interpretedStep execute chain).chain

/-- The message material `offset` steps along `chain`. -/
noncomputable def keyAt (execute : KdfInterpreter) (chain : RatchetChain) (offset : Nat) : RatchetMaterial :=
  (interpretedStep execute ((step execute)^[offset] chain)).material

/-- A ratchet model whose chain and material functions are the interpreter's; its AEAD fields are inert. -/
private noncomputable def model (execute : KdfInterpreter) : Ratchet.Crypto RatchetChain RatchetMaterial Unit Unit Unit where
  kdfChain := step execute
  kdfMsg := fun chain => (interpretedStep execute chain).material
  enc := fun _ _ _ => ()
  dec := fun _ _ _ => some ()
  dec_enc := fun _ _ _ => rfl

private theorem model_key (execute : KdfInterpreter) (chain : RatchetChain) (offset : Nat) :
    Ratchet.msgKeyAt (withInterpreter (model execute) execute) chain offset = keyAt execute chain offset := rfl

/-- Every functional KDF callback reduces a receive trace to its terminal phase, for every reached outcome. -/
theorem trace_support {Context Plaintext S : Type} (execute : KdfInterpreter)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (kdf : ∀ request state (reply : RatchetKdfResponse × S), reply ∈ support ((impl (.inl request)).run state) →
      reply.1 = execute request)
    {start final : ReceiveEffect Context} {count : Nat} (trace : ReceiveKdfTrace execute start final count)
    (state : S) (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program start)).run state)) :
    ∃ reached, result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program final)).run reached) := by
  induction trace generalizing state with
  | refl => exact ⟨state, supported⟩
  | step pending next final count resumed tail ih =>
      rw [RawCtxOwnerOracle.program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at supported
      obtain ⟨reply, called, rest⟩ := supported
      have same : reply.1 = execute pending.request := kdf pending.request state reply called
      have exact : RawCtxOwnerOracle.resume pending reply.1 = next := by
        rw [same]
        exact RustM.ok.inj ((RawCtxOwnerOracle.resume_exact pending (execute pending.request)).symm.trans resumed)
      rw [exact] at rest
      exact ih reply.2 rest

/-- An opening phase publishes exactly the extracted finish of the callback's reply. -/
theorem open_support {Context Plaintext S : Type}
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (opened : ReceiveOpen Context) (state : S) (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program (.ReceiveOpenRequested opened))).run state)) :
    ∃ reply : core.option.Option Plaintext × S, reply ∈ support ((impl (.inr opened)).run state) ∧
      result = (RawCtxOwnerOracle.finish opened reply.1, reply.2) := by
  rw [RawCtxOwnerOracle.program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    mem_support_bind_iff] at supported
  obtain ⟨reply, called, rest⟩ := supported
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
  exact ⟨reply, called, rest⟩

private theorem index_unique (cache : control.SequenceCache) (unique : (control.cacheSeqs cache).Nodup)
    (left right : Nat) (leftLive : left < cache.len.val) (rightLive : right < cache.len.val)
    (same : (cache.entries.val[left]!).val = (cache.entries.val[right]!).val) : left = right :=
  List.inj_on_of_nodup_map unique (List.mem_range.mpr leftLive) (List.mem_range.mpr rightLive) same

/-- A relative future publication from an empty cache stores the relative message key of every skipped sequence, read through the exact skipped getter. -/
theorem result_skipped {AD PT CT : Type} (cr : Ratchet.Crypto RatchetChain RatchetMaterial AD PT CT)
    (entry : ConcreteRatchetKernel) (target : Std.U64)
    (published : refined.RefinedRatchet RatchetChain RatchetChain RatchetMaterial)
    (result : RelativeFutureResult cr entry target published)
    (empty : entry.refined.control.receive_cache.len.val = 0) (sequence : Std.U64)
    (above : entry.refined.control.receive_sequence.val < sequence.val) (below : sequence.val < target.val) :
    RawCtxProtocolReveals.skippedKey ⟨published⟩ sequence =
      .Some (Ratchet.msgKeyAt cr entry.refined.receive_chain (sequence.val - entry.refined.control.receive_sequence.val - 1)) := by
  obtain ⟨offset, offsetEq⟩ : ∃ offset, offset = sequence.val - entry.refined.control.receive_sequence.val - 1 := ⟨_, rfl⟩
  rw [← offsetEq]
  have inRange : offset < target.val - entry.refined.control.receive_sequence.val - 1 := by omega
  obtain ⟨cached, slot, tagged, material⟩ := result.staged offset inRange
  rw [empty, Nat.zero_min, Nat.zero_add] at slot
  have longer := result.length
  have cap := result.valid.control.capacity
  change published.control.receive_cache.len.val ≤ 50 at cap
  have liveSlot := result.valid.slots offset (by omega)
  rw [slot] at liveSlot
  obtain ⟨live, entryTag⟩ := liveSlot
  have tag : cached.sequence = sequence := UScalar.eq_of_val_eq (by rw [tagged]; omega)
  obtain ⟨found, lookup, foundLive, foundTag⟩ := control.lookup_receive_key_complete published.control sequence offset
    result.valid.control.capacity live (by rw [← entryTag, tag])
  have sameIndex : found.val = offset :=
    index_unique published.control.receive_cache result.valid.control.unique found.val offset foundLive live
      (by rw [foundTag, ← entryTag, tag])
  have value := BeaconcryptCore.Refinement.RatchetAccessors.refined_receive_key_value published found sequence cached
    (by have := result.valid.control.capacity; change _ ≤ 50 at this; omega) lookup (by rw [sameIndex]; exact slot)
  simp only [tag, ↓reduceIte] at value
  have exact := RawCtxProtocolReveals.skipped_exact ⟨published⟩ sequence
  rw [RustM.ok.inj (exact.symm.trans value), material]

/-- The actual receive program on an empty-cache receiver at a later sequence, under any functional KDF callback: whenever it returns a plaintext, the published kernel holds every skipped sequence with its relative message key. -/
theorem receive_skipped {Context Plaintext S : Type} (execute : KdfInterpreter)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (kdf : ∀ request state (reply : RatchetKdfResponse × S), reply ∈ support ((impl (.inl request)).run state) →
      reply.1 = execute request)
    (entry : ConcreteRatchetKernel) (valid : refined.ValidRefined entry.refined)
    (empty : entry.refined.control.receive_cache.len.val = 0) (target : Std.U64)
    (future : entry.refined.control.receive_sequence.val < target.val)
    (gap : target.val - entry.refined.control.receive_sequence.val - 1 ≤ 50)
    (context : Context) (state : S) (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.receive entry target context)).run state))
    (plaintext : Plaintext) (accepted : result.1.2 = .Some plaintext) :
    ∀ sequence : Std.U64, entry.refined.control.receive_sequence.val < sequence.val → sequence.val < target.val →
      RawCtxProtocolReveals.skippedKey result.1.1 sequence =
        .Some (keyAt execute entry.refined.receive_chain (sequence.val - entry.refined.control.receive_sequence.val - 1)) := by
  obtain ⟨pending, opened, began, trace, relative⟩ := relative_begin_receive_future_trace (model execute) execute
    entry context target valid future (by omega)
  have beginEq : RawCtxOwnerOracle.begin entry target context = .ReceiveKdfRequested pending :=
    RustM.ok.inj ((RawCtxOwnerOracle.begin_exact entry target context).symm.trans began)
  rw [RawCtxOwnerOracle.receive, beginEq] at supported
  obtain ⟨reached, terminal⟩ := trace_support execute impl kdf trace state result supported
  obtain ⟨reply, _called, same⟩ := open_support impl opened reached result terminal
  subst same
  cases replied : reply.1 with
  | none =>
      rw [replied, RawCtxOwnerOracle.finish_none] at accepted
      cases accepted
  | some opening =>
      obtain ⟨published, finished, kernel⟩ := relative.finish_some (model execute) entry context target opened opening
      have finishEq := RawCtxOwnerOracle.finish_exact opened (.Some opening)
      rw [finished] at finishEq
      have kernelEq := congrArg Prod.fst (RustM.ok.inj finishEq)
      intro sequence above below
      change RawCtxProtocolReveals.skippedKey (RawCtxOwnerOracle.finish opened (.Some opening)).1 sequence = _
      rw [← kernelEq, ← model_key]
      exact result_skipped (withInterpreter (model execute) execute) entry target published kernel empty sequence above below

/-- A send chain started at the receiver's chain and counter used, for its message `sequence`, exactly the skipped material the receiver stores for that sequence. -/
theorem tested_material (execute : KdfInterpreter) (origin : RatchetChain) (start count : Nat) (sequence : Std.U64)
    (position : sequence.val = start + count + 1) :
    (interpretedStep execute ((step execute)^[count] origin)).material = keyAt execute origin (sequence.val - start - 1) := by
  have offset : sequence.val - start - 1 = count := by omega
  rw [offset]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.keyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.keyAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.trace_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.trace_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.open_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.open_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.result_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.result_skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.receive_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.receive_skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.tested_material' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadKernel.tested_material
