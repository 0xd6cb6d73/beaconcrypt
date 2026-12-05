-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotInitialPending

/-! Server initial preparation retains the original initial-KDF and ratchet-KDF bookkeeping, literal root-reference lookup and one first-chain preparation. Only the returned pending capability has an opaque material payload; the private source projection restores the complete actual result and lower state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot interpret)
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore (Result)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

private theorem schedule_bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem schedule_pure_apply {S A : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The actual root reference and original public initializer return an opaque directional capability. -/
abbrev InitialSpec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request →ₒ
  RustM (Result (Pending Kernel))

/-- Literal reference lookup keeps every native, provider, receipt and memo coordinate. -/
noncomputable def referenceHandle {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (reference : RegistrationNativeSecretWord.Key) : ServiceM n source P KemSK CellService.Handle :=
  fun before => pure (before.1.1.roots reference, before)

/-- The Server uses the same two marker updates and one original first-chain preparation. -/
noncomputable def serverSchedule {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) :
    QueryImpl InitialSpec (ServiceM n source P KemSK) := fun request => do
  recordKind .initialKdf false
  recordKind .ratchetKdf true
  let rootHandle ← referenceHandle request.1
  let born ← StateT.lift (simulateQ cellQueries (prepareBirth kdf false rootHandle))
  match born with
  | none => pure .div
  | some value => pure (initialPending request.2 value)

private theorem schedule_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : InitialSpec.Domain) (before : State n source P KemSK) :
    ((serverSchedule kdf request).run before) =
      (fun born => ((match born with | none => .div | some value => initialPending request.2 value),
        recordKindState .ratchetKdf true (recordKindState .initialKdf false before))) <$>
      simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1)) := by
  simp only [serverSchedule, recordKind, referenceHandle, StateT.run, schedule_bind_apply,
    pure_bind, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

private def sourceKindState {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kind : RegistrationWorldAgreement.RecordCall) (chargeKdf : Bool)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let world := before.1.1.server.world.world
  let counts := if chargeKdf then { world.primitive.1 with
    native := Function.update world.primitive.1.native RawCtxMixedOwner.CallKind.kdf (world.primitive.1.native .kdf + 1) }
    else world.primitive.1
  (({ before.1.1 with server := { before.1.1.server with world :=
    { before.1.1.server.world with
      recordRequests := before.1.1.server.world.recordRequests ++ [kind]
      world := { world with primitive := (counts, world.primitive.2) } } } }, before.1.2), before.2)

private theorem source_schedule_run {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (request : RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH kdf request).run before) =
      (fun born => ((match born with | none => .div | some value => RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialPendingH request.2 value),
        sourceKindState .ratchetKdf true (sourceKindState .initialKdf false before))) <$>
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.prepareBirthH kdf false (before.1.1.roots request.1) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.recordKindH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.referenceHandleH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
    StateT.run, schedule_bind_apply, map_pure, pure_bind,
    Bool.false_eq_true, ite_false, ite_true, StateT.lift]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply bind_congr
  intro born
  cases born <;> rfl

/-- The actual Server schedule restores every original branch and full Word/CTX result, with no source or invariant premise. -/
theorem server_schedule_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    let key := CellService.keyAt crypto world (direction, ordinal)
    (fun result => ((RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust
        (projectPending key) result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverScheduleH crypto request).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [schedule_run, source_schedule_run]
  simp only [simulateQ_map, StateT.run_map]
  rw [source_cells]
  simp only [Functor.map_map]
  have roots : (projectState (CellService.keyAt crypto world (direction, ordinal)) ctx.2.cache before).1.1.roots = before.1.1.roots := rfl
  rw [roots, ← prepare_birth_source crypto world stop direction ordinal false (before.1.1.roots request.1)]
  simp only [Functor.map_map]
  congr 1
  funext born
  cases born with
  | none => rfl
  | some born =>
    simp only [Option.map_some, initial_pending_source]
    rfl

/-- Actual supported preparation preserves all initialized prefix facts internally, including every old receipt cut. -/
theorem server_schedule_prefix {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : InitialSpec.Domain) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before)
    (result : (RustM (Result (Pending Kernel)) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((serverSchedule crypto request).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [schedule_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  rw [source_cells] at supported
  simp only [support_map] at supported
  obtain ⟨raw, reached, rfl⟩ := supported
  obtain ⟨born, _reached, rfl⟩ := reached
  have first := record_kind_prefix real decode ctxCrypto key crypto world stop direction ordinal
    .initialKdf false before ctx held (((), recordKindState .initialKdf false before), ctx)
    (by simp only [recordKind, StateT.run, simulateQ_pure, schedule_pure_apply, support_pure, Set.mem_singleton_iff])
  exact record_kind_prefix real decode ctxCrypto key crypto world stop direction ordinal
    .ratchetKdf true (recordKindState .initialKdf false before) ctx first
    (((), recordKindState .ratchetKdf true (recordKindState .initialKdf false before)), ctx)
    (by simp only [recordKind, StateT.run, simulateQ_pure, schedule_pure_apply, support_pure, Set.mem_singleton_iff])

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.InitialSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.InitialSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.referenceHandle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.referenceHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.serverSchedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.serverSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.serverSchedule includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordKind,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.referenceHandle,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepareBirth]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.server_schedule_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.prepare_birth_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.initial_pending_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.source_cells]
