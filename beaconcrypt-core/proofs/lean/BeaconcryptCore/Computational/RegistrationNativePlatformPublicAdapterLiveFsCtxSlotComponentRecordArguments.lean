-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordOpeningSource

/-! Ordinary record callbacks obtain only the original material/sequence/context getters while preserving both chain carriers. Constant chains are confined to the same unread getter adapter already used by HWRecords, not active kernel execution or sampling. The compiled opening invokes its exact one-hash callback and preserves optional reply/frame/Word effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening RawCtxChainInterpretation RawCtxMaterialInterpretation
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- Flat original opening arguments retain optional cached material, prepared sequence and public context, independently of both unread chain payloads. -/
noncomputable def recordArguments {Material Context : Type}
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material Context) :
    Option (RawCtxInterpretedArguments.Input Material Context) :=
  RawCtxInterpretedArguments.openArguments
    (mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain)
      (fun _ => RawCtxSelectedChain.unusedChain) pending)

private theorem chains_material {Material Value Context : Type} (interpret : Material → Value)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material Context) :
    mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain)
      (mapOpening interpret pending) =
    mapOpening interpret (mapOpeningChains (fun _ => RawCtxSelectedChain.unusedChain)
      (fun _ => RawCtxSelectedChain.unusedChain) pending) := by
  simp only [mapOpeningChains, mapOpening, mapRefined, mapChains]
  cases prepared : pending.prepared <;> rfl

/-- Arbitrary noninjective material interpretation changes only the actual selected material and retains missing/mistagged cache slots, sequence and context. -/
theorem record_arguments_map {Material Value Context : Type} (interpret : Material → Value)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material Context) :
    recordArguments (mapOpening interpret pending) =
      (recordArguments pending).map (RawCtxInterpretedArguments.mapInput interpret) := by
  rw [recordArguments, chains_material, RawCtxInterpretedArguments.openArguments_map]
  rfl

/-- These flat arguments are exactly the original native getter adapter used by HWRecords, including every absent/mistagged branch; no caller desired-input equation appears. -/
theorem record_arguments_native
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    RawCtxWholeOwner.arguments (toNative (mapOpeningChains
      (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)) =
        (recordArguments pending).map RawCtxInterpretedArguments.toOpenInput :=
  RawCtxInterpretedArguments.openArguments_native _

/-- Actual ordinary opening obtains the original optional getters and invokes ONE literal Slot compound callback; missing material issues no query and all successful API metadata uses the SAME input. -/
noncomputable def receiveOpen
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (core.option.Option RawCtxWholeOwner.Decrypted) :=
  match recordArguments pending with
  | none => pure .None
  | some input => RawCtxOwnerResult.mapReply (RawCtxInterpretedArguments.decrypted input) <$> opening input

/-- The original native pending callback is literally the original receiveNative/backend adapter with its same unread-chain getter mapping. -/
noncomputable def nativeReceiveOpen
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK))
        (core.option.Option RawCtxWholeOwner.Decrypted) :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative
    (nativeBackend setup codec reserve) (.inr (toNative (mapOpeningChains
      (fun _ => RawCtxSelectedChain.unusedChain) (fun _ => RawCtxSelectedChain.unusedChain) pending)))

/-- Exact source-neutral adapter normalization retains every reached native Word/frame effect and wraps only the actual optional plaintext; absent material remains pure refusal. -/
theorem native_receive_open
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxWholeOwner.OpenContext) :
    nativeReceiveOpen (n := n) (source := source) setup codec reserve pending =
      match recordArguments pending with
      | none => pure .None
      | some input => RawCtxOwnerResult.mapReply (RawCtxInterpretedArguments.decrypted input) <$>
          nativeOpening setup codec reserve (RawCtxInterpretedArguments.toOpenInput input) := by
  simp only [nativeReceiveOpen, RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.receiveNative,
    QueryImpl.compose, RawCtxWholeOwner.adapter, record_arguments_native]
  cases args : recordArguments pending with
  | none => simp only [Option.map_none, simulateQ_pure]
  | some input =>
      simp only [Option.map_some, bind_pure_comp, simulateQ_map, simulateQ_spec_query]
      rw [native_opening_program]
      simp only [RawCtxMixedOwner.receiveAdapter, QueryImpl.compose, RawCtxSourceOpen.nativeAdapter]
      rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
      rfl

/-- The complete actual pending-opening callback preserves Prefix on every supported branch, deriving the flat opening and its full reached states internally. Missing/mistagged material makes no call. -/
theorem receive_open_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((core.option.Option RawCtxWholeOwner.Decrypted ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((receiveOpen pending).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases args : recordArguments pending with
  | none =>
      simp only [receiveOpen, args, StateT.run_pure, simulateQ_pure,
        support_pure, Set.mem_singleton_iff] at supported
      cases supported
      exact held
  | some input =>
      simp only [receiveOpen, args, StateT.run_map, simulateQ_map, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      exact opening_prefix crypto key kdf world stop direction ordinal input past before ctx held actual reached

/-- At the SAME source key, the actual all-pending callback restores the full native optional reply/frame/Word marginal. Both chain fields, missing material and every flat opening failure remain literal; no caller getter or body law is needed. -/
theorem receive_open_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (pending : Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          (((receiveOpen pending).run past).run before))).run ctx =
      simulateQ (CellService.impl kdf world stop + CellService.coins)
        (((nativeReceiveOpen setup codec reserve
          (mapOpening (RawCtxSelectedMessageKey.interpret key) pending)).run past).run
            (projectState key ctx.2.cache before)) := by
  rw [native_receive_open, record_arguments_map]
  cases args : recordArguments pending with
  | none =>
      simp only [receiveOpen, args, Option.map_none, StateT.run_pure, simulateQ_pure, map_pure]
  | some input =>
      simp only [receiveOpen, args, Option.map_some, StateT.run_map, simulateQ_map, Functor.map_map]
      have compared := opening_source setup codec reserve key kdf world stop direction ordinal input past before ctx held
      have wrapped := congrArg (fun work => (fun result =>
        ((RawCtxOwnerResult.mapReply (RawCtxInterpretedArguments.decrypted input) result.1.1,
          result.1.2), result.2)) <$> work) compared
      have sameWrap : RawCtxInterpretedArguments.decrypted
          (RawCtxInterpretedArguments.mapInput (RawCtxSelectedMessageKey.interpret key) input) =
          RawCtxInterpretedArguments.decrypted input := rfl
      rw [sameWrap]
      simpa only [Functor.map_map] using wrapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordArguments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordArguments
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_native
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveOpen
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceiveOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceiveOpen
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordArguments includes [
  BeaconcryptCore.Computational.RawCtxInterpretedArguments.openArguments,
  BeaconcryptCore.Computational.RawCtxChainInterpretation.mapOpeningChains]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.recordArguments excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  _root_.Pqxdh.Crypto.aeadOpen,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.chainStep]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_map includes [
  BeaconcryptCore.Computational.RawCtxInterpretedArguments.openArguments_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_opening_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_native]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.opening_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.record_arguments_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_receive_open]
