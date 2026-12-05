-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordLabels

/-! Complete receive/send kernel programs run the original finite AST over their concrete BOTH-chain callbacks. Actual adaptive support supplies every reached Word/CTX/frame Prefix internally. Native companions retain the original material carrier and the same finite program; original-source comparison and surrounding storage dispatch remain separate. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The original complete receive AST keeps both actual chain handles, every skipped slot, rollback branch and actual optional opening result. -/
noncomputable def receive (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Kernel × core.option.Option RawCtxWholeOwner.Decrypted) :=
  simulateQ receiveLabels (RawCtxChainReceive.execute entry target context)

/-- The original complete send AST keeps actual advancement even when the entered seal/writer returns None. -/
noncomputable def send (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Kernel × Option RawCtxSourceSend.Encrypted) :=
  simulateQ (sendLabels decode reserve) (RawCtxChainSend.execute entry context)

/-- The native receive companion uses the SAME full AST with the original material carrier and actual native callbacks. -/
noncomputable def nativeReceive
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) (target : Std.U64)
    (context : RawCtxWholeOwner.OpenContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH × core.option.Option RawCtxWholeOwner.Decrypted) :=
  simulateQ (nativeReceiveLabels setup codec reserve) (RawCtxChainReceive.execute entry target context)

/-- The native send companion retains the same original advanced kernel/optional reply and all actual native effects. -/
noncomputable def nativeSend
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH)
    (context : RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK))
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH × Option RawCtxSourceSend.Encrypted) :=
  simulateQ (nativeSendLabels setup codec reserve) (RawCtxChainSend.execute entry context)

private theorem callbacks_program_prefix {ι : Type} {spec : OracleSpec ι}
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (impl : QueryImpl spec (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK)))
    (queries : ∀ query past before ctx, PrefixInv key ctx before →
      ∀ result ∈ support ((simulateQ (Component.source decode crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          (((impl query).run past).run before))).run ctx), PrefixInv key result.2 result.1.2)
    (work : OracleComp spec A)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ impl work).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  have transported : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (Component.Aux.interpret decode crypto key kdf world stop direction ordinal impl) work).run
        ((past, before), ctx)) := by
    rw [Component.Aux.program_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact simulateQ_run_preserves_inv_of_query
    (Component.Aux.interpret decode crypto key kdf world stop direction ordinal impl)
    (fun state => PrefixInv key state.2 state.1.2)
    (fun query state held reached support => by
      rcases state with ⟨⟨past, before⟩, ctx⟩
      rw [Component.Aux.query_run, support_map] at support
      obtain ⟨actual, actualSupport, rfl⟩ := support
      exact queries query past before ctx held actual actualSupport)
    work ((past, before), ctx) held _ transported

/-- Every adaptive program over the ACTUAL receive callbacks preserves full reached Prefix, with concrete per-query facts internally supplied rather than a caller body certificate. -/
theorem receive_program_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (ReceiveLabelSpec Slot) A)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ receiveLabels work).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  callbacks_program_prefix _ crypto key kdf world stop direction ordinal receiveLabels
    (fun query past before ctx held result supported =>
      receive_labels_prefix crypto key kdf world stop direction ordinal query past before ctx held result supported)
    work past before ctx held result supported

/-- Every adaptive program over the ACTUAL send callbacks preserves full reached Prefix, deriving every all-outcome sealing/writer fact internally. -/
theorem send_program_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (work : OracleComp (SendLabelSpec Slot) A)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((A × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((simulateQ (sendLabels decode reserve) work).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  callbacks_program_prefix decode crypto key kdf world stop direction ordinal (sendLabels decode reserve)
    (fun query past before ctx held result supported =>
      send_labels_prefix decode crypto key kdf world stop direction ordinal reserve query past before ctx held result supported)
    work past before ctx held result supported

/-- The complete actual receive controller supplies its finite AST internally and preserves Prefix through every original skip, cached/future, rollback and optional failure branch. -/
theorem receive_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((receive entry target context).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  receive_program_prefix crypto key kdf world stop direction ordinal
    (RawCtxChainReceive.execute entry target context) past before ctx held result supported

/-- The complete actual send controller supplies its finite AST internally, retaining actual advancement after every active failed sealing/writer result. -/
theorem send_prefix
    (decode : RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Kernel × Option RawCtxSourceSend.Encrypted) ×
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) × State n source P KemSK) ×
        (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((send decode reserve entry context).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  send_program_prefix decode crypto key kdf world stop direction ordinal reserve
    (RawCtxChainSend.execute entry context) past before ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_program_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_program_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveLabels,
  BeaconcryptCore.Computational.RawCtxChainReceive.execute]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendLabels,
  BeaconcryptCore.Computational.RawCtxChainSend.execute]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_labels_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_labels_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_program_prefix,
  BeaconcryptCore.Computational.RawCtxChainReceive.execute]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_program_prefix,
  BeaconcryptCore.Computational.RawCtxChainSend.execute]
