-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialWord

/-! Actual first-record query accounting is the same complete Word seal operation already used by the local source/prefix laws, followed by the original chronological markers. The temporary reached Boolean does not alter the source state or add a query. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem initial_modify_run {S : Type} {m : Type → Type} [Monad m]
    (f : S → S) (before : S) : (modify f : StateT S m Unit).run before = pure ((), f before) := rfl

/-- The actual material dispatcher preserves the exact complete Word seal result, with its local reached Boolean and original post-seal/hash markers. -/
theorem account_material_word (decode : RawDecoder) (material : Slot) (context : CtxRecordContext)
    (plaintext : List UInt8) (seen : Bool) :
    (accountSeal (n := n) (source := source) (P := P) (KemSK := KemSK) material context
      (Material.sealingCall decode material context plaintext)).run seen = (do
      let reply ← recordSealWord decode material context plaintext
      match reply with
      | none => pure (none, true)
      | some record => do
          recordKind .seal false
          recordKind .hash false
          pure (some record, true)) := by
  rw [account_seal_run]
  funext before
  change StateT.run _ before = StateT.run _ before
  simp only [StateT.run_bind, StateT.run_lift, recordSealWord, world_work_run]
  simp only [recordSealWorld, StateT.run, map_bind, map_pure, bind_assoc, pure_bind]
  apply bind_congr
  intro reply
  cases reply with
  | none => rfl
  | some record =>
      change StateT.run _ before = StateT.run _
        (replaceRecord (afterRecordSeal material context record before.1.1.server.world.world) before)
      rw [StateT.run_bind, world_work_run, initial_modify_run]
      simp only [map_pure, pure_bind]


/-- The actual initial capability supplies the same complete seal operation and original markers without a caller shape premise. -/
theorem initial_material_word {K : Type} (decode : RawDecoder)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Aeneas.Std.Slice Aeneas.Std.U8) (seen : Bool) :
    (simulateQ (queries (n := n) (source := source) (P := P) (KemSK := KemSK) value.material
      (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
      (Material.initialSeal decode value plaintext)).run seen = (do
      let reply ← recordSealWord decode value.material
        (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
        (TranscriptAuthParts.absSlice plaintext)
      match reply with
      | none => pure (none, true)
      | some record => do
          recordKind .seal false
          recordKind .hash false
          pure (some record, true)) := by
  rw [initial_query]
  unfold Material.initialSeal
  exact account_material_word decode value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value) _ seen

private theorem seal_kind_prefix (key : CtxKey)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (kind : RegistrationWorldAgreement.RecordCall)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx (recordKindState kind false before) := by
  rcases held with ⟨domain, present, native, untouched⟩
  refine ⟨domain, present, ⟨native.1, ?_⟩, untouched⟩
  exact Cache.local_post (A := List RegistrationWorldAgreement.RecordCall)
    (B := List RegistrationWorldAgreement.RecordCall) key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.recordRequests (fun _ calls => calls ++ [kind]) native.2

/-- Every actual real material seal derives the full post-prefix with its original markers and temporary Boolean, including component refusal. -/
theorem account_material_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : List UInt8) (seen : Bool)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : ((Option CtxRomRecord × Bool) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((accountSeal material context (Material.sealingCall decode material context plaintext)).run seen).run before))).run
        (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  rw [account_material_word] at supported
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨sealed, sealedSupport, tailSupport⟩ := supported
  have afterSeal := record_seal_word_prefix decode crypto key kdf world stop direction ordinal
    material context plaintext before next ctx held sealed sealedSupport
  rcases sealed with ⟨⟨reply, reached⟩, after⟩
  cases reply with
  | none =>
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at tailSupport
      subst result
      exact afterSeal
  | some record =>
      simp only [StateT.run] at tailSupport
      subst result
      exact seal_kind_prefix key after .hash _ (seal_kind_prefix key after .seal _ afterSeal)


/-- The actual initial-record seal derives all complete post-prefix facts internally from its incoming local prefix and genuine support. -/
theorem initial_seal_prefix {K : Type}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)
    (value : RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending.Pending K)
    (plaintext : Aeneas.Std.Slice Aeneas.Std.U8) (seen : Bool)
    (before : State n source P KemSK) (next : Nat) (ctx : AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key (next, ctx) before)
    (result : ((Option CtxRomRecord × Bool) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source true decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (queries value.material
          (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value))
            (Material.initialSeal decode value plaintext)).run seen).run before))).run (next, ctx))) :
    PrefixInv key result.2 result.1.2 := by
  rw [initial_query] at supported
  unfold Material.initialSeal at supported
  exact account_material_prefix decode crypto key kdf world stop direction ordinal value.material
    (RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotSealing.context value)
    (TranscriptAuthParts.absSlice plaintext) seen before next ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_material_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_material_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_seal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_seal_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_seal_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.world_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_seal_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_seal_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.initial_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Initial.account_material_prefix]
