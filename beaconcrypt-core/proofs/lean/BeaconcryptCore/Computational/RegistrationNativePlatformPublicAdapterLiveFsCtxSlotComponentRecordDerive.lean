-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBundleFrame

/-! Record derivation keeps both original directional chain handles and returns a material slot. The actual one-step cell query precedes exactly one native KDF charge, retaining the complete Word, histories, provider, root cache and CTX state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private def charged (before : State n source P KemSK) : State n source P KemSK :=
  let record := before.1.1.server.world.world
  let counts : SourceValue PqxdhRecordLiftWorld.Counts := fun key cache =>
    {record.primitive.1 key cache with native := (Function.update (record.primitive.1 key cache).native
      RawCtxMixedOwner.CallKind.kdf ((record.primitive.1 key cache).native .kdf + 1))}
  replaceRecord {record with primitive := (counts, record.primitive.2)} before

private def nativeCharged
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive record.primitive} before

private theorem charged_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (charged before) = nativeCharged (projectState key cache before) := rfl

private theorem charged_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) : PrefixInv key ctx (charged before) := by
  rcases held with ⟨domain, present, ⟨counts, markers⟩, untouched⟩
  refine ⟨domain, present, ⟨?_, markers⟩, untouched⟩
  exact Cache.local_post (A := PqxdhRecordLiftWorld.Counts) (B := PqxdhRecordLiftWorld.Counts)
    key before.1.1.server.world.world.primitive.2 before.1.1.server.world.world.primitive.1
    (fun _ current => {current with native := (Function.update current.native RawCtxMixedOwner.CallKind.kdf
      (current.native .kdf + 1))}) counts

/-- Actual record derivation executes the original directional cell step once and adds its original one native KDF charge, without a source key or material evaluator. -/
noncomputable def derive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    ServiceM n source P KemSK (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) := fun before =>
  (fun result => (result, charged before)) <$> simulateQ cellQueries (step chain)

/-- The original concrete derive leaf commits its actual reached primitive into the same complete native Word; this source companion performs the literal original HW.deriveH. -/
noncomputable def nativeDerive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RatchetMaterial) := fun before =>
  (fun result => (result.1, replaceSourceRecord
    {before.1.1.server.world.world with primitive := result.2} before)) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH
        (QueryImpl.id' (CellService.Spec + unifSpec)) chain).run before.1.1.server.world.world.primitive

private theorem native_derive_run (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeDerive chain).run before = (fun result => (result, nativeCharged before)) <$>
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep chain := by
  simp only [nativeDerive, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH,
    StateT.run, Functor.map_map, simulateQ_id']
  rfl

/-- The actual complete directional derive run retains the same original cell reply, full reached Word and unchanged entire CTX, with no caller invariant or source promise. -/
theorem derive_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((derive chain).run before))).run ctx =
      (fun result => ((result, charged before), ctx)) <$>
        simulateQ (implementation crypto world stop direction ordinal + CellService.coins) (step chain) := by
  change (simulateQ (Component.source decode ctxCrypto key)
    (simulateQ (evaluateCells crypto world stop direction ordinal)
      ((fun result => (result, charged before)) <$> simulateQ cellQueries (step chain)))).run ctx = _
  rw [simulateQ_map, simulateQ_map, StateT.run_map, Component.source_cells]
  simp only [Functor.map_map]

/-- Interpreting only the returned material restores the original directional derive reply, full native Word and unchanged complete CTX at the same actual selected coordinate; every known alias stays known. -/
theorem derive_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    let key := CellService.keyAt crypto world (direction, ordinal)
    (fun result => (((result.1.1.1, RawCtxSelectedMessageKey.interpret key result.1.1.2),
      projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((derive chain).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((nativeDerive chain).run (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [derive_run, native_derive_run, simulateQ_map]
  simp only [Functor.map_map, charged_source]
  have law := step_exact crypto world stop direction ordinal chain
  have transported := congrArg (fun work =>
    (fun result => ((result, nativeCharged
      (projectState (CellService.keyAt crypto world (direction, ordinal)) ctx.2.cache before)), ctx)) <$> work) law
  simpa only [Functor.map_map, Prod.map_def, id_eq] using transported

/-- Every actual record derive result retains full combined Prefix, with changed KDF-counter locality supplied internally; no selected position, kind, freshness or body certificate is assumed. -/
theorem derive_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((derive chain).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [derive_run, support_map] at supported
  obtain ⟨actual, _reached, rfl⟩ := supported
  exact charged_prefix key ctx before held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeDerive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeDerive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cellQueries]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeDerive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.deriveH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source_cells]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.step_exact,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_run]
