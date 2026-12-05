-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordPrograms

/-! Source-only callback interpretation keeps the exact flat Frames/Word/CTX carrier. Query equations restore both actual material replies and complete native state across the two material specs. The concrete runtime callbacks remain unchanged; whole kernel/source/storage composition is separate. -/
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

/-- Exact complete interpreted frame/Word/CTX association, retaining every changing coordinate. -/
abbrev FlowState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames × State n source P KemSK) ×
    (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)

/-- Exact original complete frame/native-Word association. -/
abbrev NativeFlowState (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames ×
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK

/-- Source-only projection uses the SAME reached CTX cache and retains all frames and complete native fields. -/
def projectFlow (key : CtxKey) (before : FlowState n source P KemSK) : NativeFlowState n source P KemSK :=
  (before.1.1, projectState key before.2.2.cache before.1.2)

/-- All existing local source facts are evaluated on the actual complete reached state, without a new invariant field. -/
def FlowPrefix (key : CtxKey) (before : FlowState n source P KemSK) : Prop :=
  PrefixInv key before.2 before.1.2

/-- The actual receive callbacks are interpreted through the fixed Envelope component, retaining full Frames/Word/CTX. -/
noncomputable def interpretedReceive (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) :
    QueryImpl (ReceiveLabelSpec Slot) (StateT (FlowState n source P KemSK) ProbComp) :=
  Component.Aux.interpret RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key
    kdf world stop direction ordinal receiveLabels

/-- The actual unfiltered send callbacks use the SAME fixed component and keep every reached frame/Word/CTX effect. -/
noncomputable def interpretedSend (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl (SendLabelSpec Slot) (StateT (FlowState n source P KemSK) ProbComp) :=
  Component.Aux.interpret RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key
    kdf world stop direction ordinal
      (sendLabels RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve)

/-- The original receive callbacks keep their SAME complete native frame/Word state and original Cell/coin interpreter. -/
noncomputable def nativeReceiveInterpretation
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat) :
    QueryImpl (ReceiveLabelSpec RatchetMaterial) (StateT (NativeFlowState n source P KemSK) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nativeInterpret kdf world stop
    (nativeReceiveLabels setup codec reserve)

/-- The original send callbacks keep their SAME complete native frame/Word state and original Cell/coin interpreter. -/
noncomputable def nativeSendInterpretation
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World) (stop : Direction → Nat) :
    QueryImpl (SendLabelSpec RatchetMaterial) (StateT (NativeFlowState n source P KemSK) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.nativeInterpret kdf world stop
    (nativeSendLabels setup codec reserve)

/-- The actual receive KDF query restores its exact interpreted material reply and complete native state at keyAt, without an invariant or caller source law. -/
theorem receive_kdf_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : FlowState n source P KemSK) :
    let key := CellService.keyAt kdf world (direction, ordinal)
    Prod.map (Prod.map id (RawCtxSelectedMessageKey.interpret key)) (projectFlow key) <$>
      (interpretedReceive setup.source.crypto key kdf world stop direction ordinal (.inl chain)).run before =
        (nativeReceiveInterpretation setup codec reserve kdf world stop (.inl chain)).run (projectFlow key before) := by
  dsimp only
  rw [interpretedReceive, Component.Aux.query_run,
    nativeReceiveInterpretation, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run]
  simp only [receiveLabels, nativeReceiveLabels, Functor.map_map]
  have law := frame_derive_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
    setup.source.crypto kdf world stop direction ordinal chain before.1.1 before.1.2 before.2
  have wrapped := congrArg (fun work => (fun result =>
    (result.1.1.1, (result.1.1.2, result.1.2))) <$> work) law
  simp only [Functor.map_map, Prod.map_def, id_eq, projectFlow] at wrapped ⊢
  convert wrapped using 1 <;> rfl

/-- Every actual receive-opening query restores its complete native reply/state marginal at the SAME source key, with actual arguments and all failure branches supplied internally. -/
theorem receive_open_query_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (pending : RawCtxInterpretedOpening.Opening RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : FlowState n source P KemSK) (held : FlowPrefix key before) :
    Prod.map id (projectFlow key) <$>
      (interpretedReceive setup.source.crypto key kdf world stop direction ordinal (.inr pending)).run before =
        (nativeReceiveInterpretation setup codec reserve kdf world stop
          (.inr (RawCtxInterpretedOpening.mapOpening (RawCtxSelectedMessageKey.interpret key) pending))).run
            (projectFlow key before) := by
  rw [interpretedReceive, Component.Aux.query_run,
    nativeReceiveInterpretation, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run]
  simp only [receiveLabels, nativeReceiveLabels, Functor.map_map]
  have law := receive_open_source setup codec reserve key kdf world stop direction ordinal pending
    before.1.1 before.1.2 before.2 held
  have wrapped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) law
  simp only [Functor.map_map, Prod.map_def, id_eq, projectFlow] at wrapped ⊢
  convert wrapped using 1 <;> rfl

/-- The actual send KDF query restores the SAME material reply and complete native state at keyAt, without any invariant or source premise. -/
theorem send_kdf_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : FlowState n source P KemSK) :
    let key := CellService.keyAt kdf world (direction, ordinal)
    Prod.map (Prod.map id (RawCtxSelectedMessageKey.interpret key)) (projectFlow key) <$>
      (interpretedSend setup.source.crypto key kdf world stop direction ordinal reserve (.inl chain)).run before =
        (nativeSendInterpretation setup codec reserve kdf world stop (.inl chain)).run (projectFlow key before) := by
  dsimp only
  rw [interpretedSend, Component.Aux.query_run,
    nativeSendInterpretation, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run]
  simp only [sendLabels, nativeSendLabels, Functor.map_map]
  have law := frame_derive_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
    setup.source.crypto kdf world stop direction ordinal chain before.1.1 before.1.2 before.2
  have wrapped := congrArg (fun work => (fun result =>
    (result.1.1.1, (result.1.1.2, result.1.2))) <$> work) law
  simp only [Functor.map_map, Prod.map_def, id_eq, projectFlow] at wrapped ⊢
  convert wrapped using 1 <;> rfl

/-- Every actual unfiltered send-seal query restores its complete native reply/state marginal, including all entered/refusal/writer states, with no caller nonce, width or callback condition. -/
theorem send_seal_query_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (key : CtxKey) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (before : FlowState n source P KemSK) (held : FlowPrefix key before) :
    Prod.map id (projectFlow key) <$>
      (interpretedSend setup.source.crypto key setup.source world stop direction ordinal reserve (.inr pending)).run before =
        (nativeSendInterpretation setup codec reserve setup.source world stop
          (.inr (RawCtxChainMaterialMap.sendSeal (RawCtxSelectedMessageKey.interpret key) pending))).run
            (projectFlow key before) := by
  rw [interpretedSend, Component.Aux.query_run,
    nativeSendInterpretation, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_query_run]
  simp only [sendLabels, nativeSendLabels, Functor.map_map]
  have law := send_seal_source setup codec RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
    key world stop direction ordinal reserve pending before.1.1 before.1.2 before.2 held
  have wrapped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) law
  simp only [Functor.map_map, Prod.map_def, id_eq, projectFlow, map_seal_pending_eq] at wrapped ⊢
  convert wrapped using 1 <;> rfl

/-- Every actual interpreted receive query supplies its reached full-state Prefix internally from the SAME supported callback, including changing CTX. -/
theorem interpreted_receive_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (ReceiveLabelSpec Slot).Domain) (before : FlowState n source P KemSK)
    (held : FlowPrefix key before) (result : (ReceiveLabelSpec Slot).Range query × FlowState n source P KemSK)
    (supported : result ∈ support
      ((interpretedReceive crypto key kdf world stop direction ordinal query).run before)) :
    FlowPrefix key result.2 := by
  rw [interpretedReceive, Component.Aux.query_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact receive_labels_prefix crypto key kdf world stop direction ordinal query
    before.1.1 before.1.2 before.2 held actual reached

/-- Every actual interpreted send query supplies its reached full-state Prefix internally, retaining all failed writers, frames and component histories. -/
theorem interpreted_send_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (SendLabelSpec Slot).Domain) (before : FlowState n source P KemSK)
    (held : FlowPrefix key before) (result : (SendLabelSpec Slot).Range query × FlowState n source P KemSK)
    (supported : result ∈ support
      ((interpretedSend crypto key kdf world stop direction ordinal reserve query).run before)) :
    FlowPrefix key result.2 := by
  rw [interpretedSend, Component.Aux.query_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact send_labels_prefix RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key
    kdf world stop direction ordinal reserve query before.1.1 before.1.2 before.2 held actual reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.FlowState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.FlowState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.NativeFlowState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.NativeFlowState
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.projectFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.projectFlow
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.FlowPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.FlowPrefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpretedReceive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpretedReceive
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpretedSend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpretedSend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceiveInterpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeReceiveInterpretation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSendInterpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSendInterpretation
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kdf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kdf_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kdf_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kdf_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_receive_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_receive_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_send_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_send_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpretedReceive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receiveLabels]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpretedSend includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sendLabels]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kdf_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kdf_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.frame_derive_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_receive_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_labels_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_send_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_labels_prefix]
