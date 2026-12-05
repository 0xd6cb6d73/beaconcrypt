-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSendCallback
import BeaconcryptCore.Computational.RawCtxChainMaterialMap

/-! Both ordinary kernel callback interfaces retain BOTH opaque chains, the complete changing Word, current CTX and original attempted frames. Actual KDF/open/seal implementations supply every local preservation law internally. This is the callback boundary, not a whole kernel/storage/client source certificate. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The receive interface keeps both original opaque chains, optional opening request and public reply types. -/
abbrev ReceiveLabelSpec (Material : Type) :=
  RawCtxChainReceive.ReceiveSpec RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted

/-- The send interface keeps both original opaque chains, actual pending seal and original optional ciphertext type. -/
abbrev SendLabelSpec (Material : Type) :=
  RawCtxChainSend.SendSpec RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Material RawCtxSourceSend.SealContext RawCtxSourceSend.Encrypted

/-- The existing generic material map is definitionally the same complete pending transformation; no chain, control or state field is discarded. -/
theorem map_seal_pending_eq {Send Receive Material Value Context : Type} (interpret : Material → Value)
    (pending : RawCtxChainSend.Seal Send Receive Material Context) :
    mapSealPending interpret pending = RawCtxChainMaterialMap.sendSeal interpret pending := rfl

/-- One actual directional derive is lifted through the attempted-frame layer without changing or rebuilding its reached Word. -/
noncomputable def frameDerive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) :=
  StateT.lift (derive chain)

/-- The native counterpart performs the original directional derive and retains the same attempted frames. -/
noncomputable def nativeFrameDerive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RatchetMaterial) :=
  StateT.lift (nativeDerive chain)

/-- The concrete receive callbacks execute the SAME directional step or literal all-pending compound opening, without a source evaluator or caller callback certificate. -/
noncomputable def receiveLabels : QueryImpl (ReceiveLabelSpec Slot)
    (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames (ServiceM n source P KemSK))
  | .inl chain => frameDerive chain
  | .inr pending => receiveOpen pending

/-- The concrete send callbacks execute the SAME directional step or literal all-pending unfiltered seal/writer callback. -/
noncomputable def sendLabels (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) : QueryImpl (SendLabelSpec Slot)
    (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames (ServiceM n source P KemSK))
  | .inl chain => frameDerive chain
  | .inr pending => sendSeal decode reserve pending

/-- The native receive callbacks are precisely the original derive and pending-opening companions with complete actual state. -/
noncomputable def nativeReceiveLabels
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) : QueryImpl (ReceiveLabelSpec RatchetMaterial)
    (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
  | .inl chain => nativeFrameDerive chain
  | .inr pending => nativeReceiveOpen setup codec reserve pending

/-- The native send callbacks are precisely the original derive and pending-seal companions with complete actual state. -/
noncomputable def nativeSendLabels
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) : QueryImpl (SendLabelSpec RatchetMaterial)
    (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
  | .inl chain => nativeFrameDerive chain
  | .inr pending => nativeSendSeal setup codec reserve pending

/-- Actual derive support preserves full Prefix and the untouched original frame list, with all changed KDF-count facts supplied by the concrete implementation. -/
theorem frame_derive_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((frameDerive chain).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  simp only [frameDerive, StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact derive_prefix decode crypto key kdf world stop direction ordinal chain before ctx held actual reached

/-- The SAME frame-lifted derive restores the original full native Word JOINTLY with unchanged CTX and exact material interpretation at the actual selected coordinate. No source/invariant condition is needed. -/
theorem frame_derive_source
    (decode : RawDecoder) (crypto : Pqxdh.Crypto)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    let key := CellService.keyAt kdf world (direction, ordinal)
    (fun result => ((((result.1.1.1.1, RawCtxSelectedMessageKey.interpret key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          (((frameDerive chain).run past).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl kdf world stop + CellService.coins)
          (((nativeFrameDerive chain).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  simp only [frameDerive, nativeFrameDerive, StateT.run_lift, bind_pure_comp,
    StateT.run_map, simulateQ_map, Functor.map_map]
  have law := derive_source decode crypto kdf world stop direction ordinal chain before ctx
  have wrapped := congrArg (fun work => (fun result => (((result.1.1, past), result.1.2), result.2)) <$> work) law
  simpa only [Functor.map_map] using wrapped

/-- Every actual receive-label query supplies its full post-Prefix internally from the SAME supported concrete callback. -/
theorem receive_labels_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (ReceiveLabelSpec Slot).Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((ReceiveLabelSpec Slot).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((receiveLabels query).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | inl chain => exact frame_derive_prefix _ crypto key kdf world stop direction ordinal chain past before ctx held result supported
  | inr pending => exact receive_open_prefix crypto key kdf world stop direction ordinal pending past before ctx held result supported

/-- Every actual send-label query supplies its full post-Prefix internally, retaining all entered-refusal and reached writer effects. -/
theorem send_labels_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (query : (SendLabelSpec Slot).Domain)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((SendLabelSpec Slot).Range query ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((sendLabels decode reserve query).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | inl chain => exact frame_derive_prefix decode crypto key kdf world stop direction ordinal chain past before ctx held result supported
  | inr pending => exact send_seal_prefix decode crypto key kdf world stop direction ordinal reserve pending past before ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ReceiveLabelSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ReceiveLabelSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.SendLabelSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.SendLabelSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.map_seal_pending_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.map_seal_pending_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frameDerive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frameDerive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeFrameDerive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeFrameDerive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveLabels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendLabels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceiveLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceiveLabels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSendLabels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSendLabels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_labels_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_labels_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_labels_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_labels_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveLabels includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frameDerive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveOpen]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendLabels includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frameDerive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveLabels excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendLabels excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.derive_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_labels_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_labels_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_prefix]
