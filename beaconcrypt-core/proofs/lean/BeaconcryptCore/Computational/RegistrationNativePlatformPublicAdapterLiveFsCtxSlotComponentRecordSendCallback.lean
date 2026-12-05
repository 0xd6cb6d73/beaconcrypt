-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordArguments

/-! The ordinary send callback carries BOTH opaque chains and seals the actual pending material/sequence/context exactly once. Its source comparison retains every entered AEAD/refusal/hash/writer effect and actual target-versus-sender routing. Whole kernel programs/storage dispatch and the final client/event laws remain separate. -/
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
open RawCtxMaterialInterpretation
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- Material interpretation changes no source control, chain, sequence or context in the actual pending seal; it need not be injective. -/
def mapSealPending {Send Receive Material Value Context : Type} (interpret : Material → Value)
    (pending : RawCtxChainSend.Seal Send Receive Material Context) : RawCtxChainSend.Seal Send Receive Value Context :=
  ⟨mapRefined interpret pending.advanced, pending.context, pending.logical, pending.sequence, interpret pending.material⟩

/-- The runtime callback obtains the literal pending flat input and wraps only the actual optional ciphertext, retaining the original target route and separate sender in the context. -/
noncomputable def sendSeal (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Option RawCtxSourceSend.Encrypted) :=
  Option.map (fun ciphertext => ⟨ciphertext, pending.context.targetId, pending.sequence⟩) <$>
    sealing decode reserve ⟨pending.material, pending.sequence, pending.context⟩

/-- The native companion invokes precisely the original send/backend adapter; unread chain conversion does not replace either chain in active kernel execution. -/
noncomputable def nativeSendSeal
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK)) (Option RawCtxSourceSend.Encrypted) :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative
    (nativeBackend setup codec reserve) (.inr (RawCtxInterpretedSend.nativeSeal
      (RawCtxChainSend.nativeSeal (fun _ => RawCtxSelectedChain.unusedChain)
        (fun _ => RawCtxSelectedChain.unusedChain) pending)))

/-- Exact original adapter normalization keeps the full native Word/frame computation, wrapping only its real optional ciphertext after every actual sealing/writer effect. -/
theorem native_send_seal
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH RatchetMaterial RawCtxSourceSend.SealContext) :
    nativeSendSeal (n := n) (source := source) setup codec reserve pending =
      Option.map (fun ciphertext => ⟨ciphertext, pending.context.targetId, pending.sequence⟩) <$>
        nativeSealing setup codec reserve ⟨pending.material, pending.sequence, pending.context⟩ := by
  simp only [nativeSendSeal, RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.sendNative,
    QueryImpl.compose, RawCtxSourceSend.adapter, RawCtxSourceSend.arguments,
    RawCtxInterpretedSend.nativeSeal, RawCtxChainSend.nativeSeal,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query]
  rw [native_sealing_program]
  simp only [RawCtxMixedOwner.sendAdapter, QueryImpl.compose, RawCtxSourceSeal.nativeAdapter]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  rfl

/-- Every supported pending-seal callback derives its reached combined Prefix from the SAME actual full sealing/writer execution, without a caller width, nonce or result condition. -/
theorem send_seal_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((Option RawCtxSourceSend.Encrypted ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((sendSeal decode reserve pending).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [sendSeal, StateT.run_map, simulateQ_map, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact sealing_prefix decode crypto key kdf world stop direction ordinal reserve
    ⟨pending.material, pending.sequence, pending.context⟩ past before ctx held actual reached

/-- The actual all-pending unfiltered callback restores the original complete native reply/frame/Word marginal at the SAME source key, retaining known aliases, every nonce and every allocator/writer outcome. Final CTX is explicitly erased; supported Prefix is retained separately. -/
theorem send_seal_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (decode : RawDecoder) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((sendSeal decode reserve pending).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((nativeSendSeal setup codec reserve
          (mapSealPending (RawCtxSelectedMessageKey.interpret key) pending)).run past).run
            (projectState key ctx.2.cache before)) := by
  rw [native_send_seal]
  simp only [sendSeal, mapSealPending, StateT.run_map, simulateQ_map, Functor.map_map]
  have compared := sealing_source setup codec decode key world stop direction ordinal reserve
    ⟨pending.material, pending.sequence, pending.context⟩ past before ctx held
  have wrapped := congrArg (fun work => (fun result =>
    (((Option.map (fun ciphertext => (⟨ciphertext, pending.context.targetId, pending.sequence⟩ :
      RawCtxSourceSend.Encrypted))) result.1.1, result.1.2), result.2)) <$> work) compared
  simpa only [Functor.map_map, RawCtxInterpretedArguments.mapInput, RawCtxInterpretedArguments.toSealInput] using wrapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapSealPending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapSealPending
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendSeal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSendSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSendSeal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendSeal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendSeal excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_send_seal]
