-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordBackend

/-! The ordinary fused CTX seal retains its literal selected/KnownCall and complete reply/state. Its bookkeeping converts the typed initial helper's one hash-effect charge to the original ordinary native.hash charge, without another hash or cryptographic evaluation. Literal raw callback source identification and actual AD/refusal/writer composition remain separate from these local prefix interfaces. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private def ordinaryCounts (before : PqxdhRecordLiftWorld.Counts) : PqxdhRecordLiftWorld.Counts :=
  {before with
    native := Function.update before.native RawCtxMixedOwner.CallKind.hash (before.native .hash + 1)
    effects := Function.update before.effects PqxdhRecordLiftInterface.EffectKind.hash (before.effects .hash - 1)}

private theorem ordinary_counts_after_seal (before : PqxdhRecordLiftWorld.Counts) (bill : Nat) :
    ordinaryCounts {before with
      uniform := before.uniform + bill
      native := Function.update before.native RawCtxMixedOwner.CallKind.sealing (before.native .sealing + 1)
      effects := Function.update before.effects PqxdhRecordLiftInterface.EffectKind.hash (before.effects .hash + 1)} =
      {before with
        uniform := before.uniform + bill
        native := (Function.update
          (Function.update before.native RawCtxMixedOwner.CallKind.sealing (before.native .sealing + 1))
          RawCtxMixedOwner.CallKind.hash (before.native .hash + 1))} := by
  simp [ordinaryCounts]

/-- Convert the already fused typed seal's internal hash-effect bookkeeping to one ordinary native.hash charge, retaining every other current/historical state field. -/
def ordinarySealCharge (before : State n source P KemSK) : State n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceRecord {record with primitive := ((fun key cache => ordinaryCounts (record.primitive.1 key cache)),
    record.primitive.2)} before

private def sourceOrdinarySealCharge
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive := (ordinaryCounts record.primitive.1, record.primitive.2)} before

/-- The private bookkeeping conversion commutes with the complete original source projection pointwise, with no cache/source/payload condition. -/
theorem ordinary_seal_charge_source (key : CtxKey) (cache : CtxRO.QueryCache) (before : State n source P KemSK) :
    projectState key cache (ordinarySealCharge before) = sourceOrdinarySealCharge (projectState key cache before) := rfl

/-- Converting the local fused-seal counter representation preserves all cache domains, old receipt cuts, marker/counter locality and the future-known invariant. -/
theorem ordinary_seal_charge_prefix (key : CtxKey) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (before : State n source P KemSK) (held : PrefixInv key ctx before) :
    PrefixInv key ctx (ordinarySealCharge before) := by
  rcases held with ⟨domain, present, ⟨counts, markers⟩, untouched⟩
  refine ⟨domain, present, ⟨?_, markers⟩, untouched⟩
  exact Cache.local_post key before.1.1.server.world.world.primitive.2
    before.1.1.server.world.world.primitive.1 (fun _ value => ordinaryCounts value) counts

/-- The returned-record metadata cancels exactly the typed helper's inserted hash-effect update and retains its SAME old-cache uniform bill plus one seal and one native.hash charge, including aliases. -/
theorem ordinary_seal_charge_counts (key : CtxKey) (cache : CtxRO.QueryCache)
    (material : Slot) (context : CtxRecordContext) (record : CtxRomRecord) (before : State n source P KemSK) :
    let previous := before.1.1.server.world.world
    let oldCache := Cache.restrict key previous.primitive.2 cache
    let counts := previous.primitive.1 key oldCache
    (ordinarySealCharge (replaceRecord (afterRecordSeal material context record previous) before)).1.1.server.world.world.primitive.1
      key cache =
      {counts with
        uniform := counts.uniform + Known.hashBill (recordSealAddress material context record.tag key).2 oldCache
        native := (Function.update
          (Function.update counts.native RawCtxMixedOwner.CallKind.sealing (counts.native .sealing + 1))
          RawCtxMixedOwner.CallKind.hash (counts.native .hash + 1))} := by
  dsimp only
  exact ordinary_counts_after_seal
    (before.1.1.server.world.world.primitive.1 key
      (Cache.restrict key before.1.1.server.world.world.primitive.2 cache))
    (Known.hashBill (recordSealAddress material context record.tag key).2
      (Cache.restrict key before.1.1.server.world.world.primitive.2 cache))

/-- One literal unfiltered typed seal retains the actual complete record and converts only its private accounting; it performs no additional hash, key evaluation or nonce-admission test. -/
noncomputable def rawSealWord (decode : RawDecoder) (material : Slot) (context : CtxRecordContext)
    (plaintext : Pqxdh.Bytes) : ServiceM n source P KemSK (Option CtxRomRecord) := fun before =>
  (fun result => (result.1, match result.1 with
    | none => result.2
    | some _ => ordinarySealCharge result.2)) <$> ((recordSealWord decode material context plaintext).run before)

private theorem raw_seal_head_run (decode : RawDecoder) (material : Slot) (context : CtxRecordContext)
    (plaintext : Pqxdh.Bytes) (before : State n source P KemSK) :
    (rawSealWord decode material context plaintext).run before =
      (fun result => (result.1, match result.1 with
        | none => result.2
        | some _ => ordinarySealCharge result.2)) <$>
          ((recordSealWord decode material context plaintext).run before) := rfl

/-- The actual fused seal run retains the same optional record and complete changing Word/CTX result while applying only the explicit private counter conversion. -/
theorem raw_seal_word_run
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((rawSealWord decode material context plaintext).run before))).run ctx =
      (fun result => ((result.1.1, match result.1.1 with
        | none => result.1.2
        | some _ => ordinarySealCharge result.1.2), result.2)) <$>
          (simulateQ (Component.source decode crypto key)
            (simulateQ (evaluateCells kdf world stop direction ordinal)
              ((recordSealWord decode material context plaintext).run before))).run ctx := by
  rw [raw_seal_head_run, simulateQ_map, simulateQ_map, StateT.run_map]

/-- SAME actual component seal support supplies full post-Prefix internally for every material constructor and nonce, with no selected-freshness, reply/tag or poststate certificate. -/
theorem raw_seal_word_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Option CtxRomRecord × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((rawSealWord decode material context plaintext).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [raw_seal_word_run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  have heldAfter := Component.record_seal_word_prefix decode crypto key kdf world stop direction ordinal
    material context plaintext before ctx.1 ctx.2 held actual reached
  cases reply : actual.1.1 with
  | none => simpa only [reply] using heldAfter
  | some record =>
      simpa only [reply] using ordinary_seal_charge_prefix key actual.2 actual.1.2 heldAfter


private def afterSealContext (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (record : CtxRomRecord) (cache : CtxRO.QueryCache) :
    Nat × AdaptiveCtxDynamicKnownKeys.SourceState :=
  match material with
  | .known value => (before.1 + 1, Known.afterSeal before.2 before.1
      (materialSealInput (.known value) context plaintext) record cache)
  | .hidden nonce => (before.1, RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSeal.after before.2
      ⟨nonce, context, plaintext⟩ record cache)

private def convertSourceResult
    (result : (Option CtxRomRecord × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :=
  ((result.1.1, match result.1.1 with
    | none => result.1.2
    | some _ => sourceOrdinarySealCharge result.1.2), result.2)

private theorem project_optional_charge (key : CtxKey) (cache : CtxRO.QueryCache)
    (reply : Option CtxRomRecord) (before : State n source P KemSK) :
    projectState key cache (match reply with | none => before | some _ => ordinarySealCharge before) =
      match reply with | none => projectState key cache before | some _ => sourceOrdinarySealCharge (projectState key cache before) := by
  cases reply <;> rfl

/-- The same actual typed seal restores a complete counted native source companion JOINTLY with exact CTX histories after the internal ordinary-charge conversion. Literal raw callback/refusal/writer identification remains separate. -/
theorem raw_seal_word_counted_source {I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((rawSealWord decode material context plaintext).run before))).run ctx =
      (fun result => ((some result.1, sourceOrdinarySealCharge result.2),
        afterSealContext material context plaintext ctx result.1 result.2.1.1.server.world.world.primitive.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.worldWorkH
            (sourceSealCore setup codec (materialKey material key) (materialSealInput material context plaintext))).run
              (projectState key ctx.2.cache before)) := by
  cases material with
  | known value =>
      have law := Component.record_seal_word_known_source setup codec decode key decode world stop direction ordinal
        value context plaintext before ctx.1 ctx.2 held.1 held.2.1 held.2.2.1.2 held.2.2.2
      have converted := congrArg (fun work => convertSourceResult <$> work) law
      rw [raw_seal_word_run]
      simpa only [Functor.map_map, convertSourceResult, project_optional_charge, afterSealContext] using converted
  | hidden nonce =>
      have law := Component.record_seal_word_hidden_source setup codec decode key world stop direction ordinal
        nonce context plaintext before ctx.1 ctx.2 held.1 held.2.1 held.2.2.1.2
      have converted := congrArg (fun work => convertSourceResult <$> work) law
      rw [raw_seal_word_run]
      simpa only [Functor.map_map, convertSourceResult, project_optional_charge, afterSealContext] using converted

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinarySealCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinarySealCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_counts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_counted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_counted_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinarySealCharge excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.touch,
  BeaconcryptCore.Computational.CtxRomAuth.ctxSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.local_post]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.recordSealWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinarySealCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealWord excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sourceSealCore]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ordinary_seal_charge_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_counted_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_known_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.record_seal_word_hidden_source]
