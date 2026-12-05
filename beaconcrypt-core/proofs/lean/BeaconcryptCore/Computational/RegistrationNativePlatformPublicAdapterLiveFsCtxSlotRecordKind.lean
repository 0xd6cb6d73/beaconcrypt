-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotHashPrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildInitial

/-! The actual Server record-kind update appends the original persistent marker and its optional native KDF charge while retaining the complete current/past Word and CTX state. These post-callback updates are separate from the Beacon frontend's detached pre-callback logging. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem kind_state_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The original persistent marker and optional native-KDF increment keep every other original field. -/
def recordKindState {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool) (before : State n source P KemSK) : State n source P KemSK :=
  let world := before.1.1.server.world.world
  let counts : SourceValue PqxdhRecordLiftWorld.Counts := fun key cache =>
    if chargeKdf then { world.primitive.1 key cache with
      native := Function.update (world.primitive.1 key cache).native RawCtxMixedOwner.CallKind.kdf
        ((world.primitive.1 key cache).native .kdf + 1) }
    else world.primitive.1 key cache
  (({ before.1.1 with server := { before.1.1.server with world :=
    { before.1.1.server.world with
      recordRequests := fun key cache => before.1.1.server.world.recordRequests key cache ++ [kind]
      world := { world with primitive := (counts, world.primitive.2) } } } }, before.1.2), before.2)

/-- The actual record-kind callback emits no new primitive query or sample. -/
noncomputable def recordKind {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool) : ServiceM n source P KemSK Unit :=
  fun before => pure ((), recordKindState kind chargeKdf before)

/-- Original Server marker/charge behavior retains full Native/provider/old receipts/root cache and all CTX state. -/
theorem record_kind_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((recordKind kind chargeKdf).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH kind chargeKdf).run
          (projectState key ctx.2.cache before)) := by
  cases chargeKdf <;>
    simp [recordKind, recordKindState, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
      kind_state_pure_apply, projectState, projectWord, projectNative, projectEnvironment, projectRecord]

/-- Every actual record-kind callback derives its complete post-prefix facts without a caller postcondition. -/
theorem record_kind_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Unit × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((recordKind kind chargeKdf).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [recordKind, StateT.run, simulateQ_pure, kind_state_pure_apply, support_pure, Set.mem_singleton_iff] at supported
  subst result
  rcases held with ⟨domain, present, native, untouched⟩
  refine ⟨domain, present, ?_, untouched⟩
  have markers := Cache.local_post (A := List RegistrationWorldAgreement.RecordCall)
    (B := List RegistrationWorldAgreement.RecordCall) key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.recordRequests (fun _ calls => calls ++ [kind]) native.2
  cases chargeKdf
  · exact ⟨native.1, markers⟩
  · exact ⟨Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts)
      key before.1.1.server.world.world.primitive.2 before.1.1.server.world.world.primitive.1
      (fun _ counts => { counts with native := Function.update counts.native RawCtxMixedOwner.CallKind.kdf (counts.native .kdf + 1) }) native.1, markers⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKindState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKindState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_kind_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_kind_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_kind_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_kind_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKindState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.record_kind_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post]
