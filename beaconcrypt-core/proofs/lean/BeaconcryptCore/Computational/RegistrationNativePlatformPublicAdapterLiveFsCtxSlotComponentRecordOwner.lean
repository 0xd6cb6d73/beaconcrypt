-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSource

/-! The actual established-owner adapter retains all raw admission and publication branches. Concrete kernel calls carry full frames/Word/CTX effects; metadata and attempted-receive counts remain literal. Native source conclusions project final CTX explicitly, with actual supported Prefix retained separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive RawCtxMaterialInterpretation
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The actual established owner keeps its complete opaque kernel, public metadata and all attempted receives. -/
abbrev RecordOwner (Metadata : Type) := RawCtxChainOwner.State Kernel Metadata

/-- Only the private material coordinates change in this source-only owner projection. -/
def mapRecordOwner (key : CtxKey) (owner : RecordOwner Metadata) :
    RawCtxChainOwner.State RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH Metadata :=
  ⟨mapRefined (RawCtxSelectedMessageKey.interpret key) owner.kernel, owner.expectedSender,
    owner.associatedData, owner.metadata, owner.rawAttempts⟩

/-- Concrete actual calls use the complete original kernel programs and the fixed Envelope, without an evaluator or caller callback law. -/
noncomputable def ownerCalls (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    RawCtxChainOwner.Calls Kernel (StateT Frames (ServiceM n source P KemSK)) :=
  ⟨receive, send RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve⟩

/-- Original native companions retain every actual backend effect and full reached Word. -/
noncomputable def nativeOwnerCalls
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    RawCtxChainOwner.Calls RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH
      (StateT Frames (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK))) :=
  ⟨nativeReceive setup codec reserve, nativeSend setup codec reserve⟩

private theorem raw_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.rawReceive calls decode raw).run owner =
      if raw.isEmpty then pure (RawCtxChainOwner.publish owner (owner.kernel, .None)) else
      match decode raw with
      | none => pure (RawCtxChainOwner.publish owner (owner.kernel, .None))
      | some frame =>
        if RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame then do
          let result ← calls.receive owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩
          pure (RawCtxChainOwner.publish owner result)
        else pure (RawCtxChainOwner.publish owner (owner.kernel, .None)) := rfl

/-- Actual empty/decode/pin/shape rejection and every admitted optional receive retain the complete native owner/frame/Word marginal. No caller admission or source certificate is required. -/
theorem owner_raw_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (owner : RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, mapRecordOwner key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((RawCtxChainOwner.rawReceive (ownerCalls reserve) decode raw).run owner).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RawCtxChainOwner.rawReceive (nativeOwnerCalls setup codec reserve) decode raw).run
          (mapRecordOwner key owner)).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [raw_owner_run, raw_owner_run]
  simp only [mapRecordOwner]
  by_cases empty : raw.isEmpty = true
  · simp only [empty, ite_true, simulateQ_pure, StateT.run_pure, map_pure,
      RawCtxChainOwner.publish]
  · simp only [empty, Bool.false_eq_true, ite_false]
    cases decoded : decode raw with
    | none =>
        simp only [simulateQ_pure, StateT.run_pure, map_pure, RawCtxChainOwner.publish]
    | some frame =>
        by_cases valid : RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame
        · simp only [valid, ite_true, ownerCalls, nativeOwnerCalls, bind_pure_comp,
            StateT.run_map, simulateQ_map, Functor.map_map]
          have law := receive_kernel_source setup codec reserve setup.source world stop direction ordinal
            owner.kernel frame.sequence ⟨raw, frame, owner.associatedData⟩ past before ctx held
          have wrapped := congrArg (fun work => (fun result =>
            (((RawCtxChainOwner.publish
              (mapRecordOwner (CellService.keyAt setup.source world (direction, ordinal)) owner) result.1.1),
                result.1.2), result.2)) <$> work) law
          simpa only [Functor.map_map, RawCtxChainOwner.publish, mapRecordOwner] using wrapped
        · simp only [valid, ite_false, simulateQ_pure, StateT.run_pure, map_pure,
            RawCtxChainOwner.publish]

/-- Every actual raw-owner result supplies its complete changing Prefix internally, including attempted-receive publication on pure rejection. -/
theorem owner_raw_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes) (owner : RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((core.option.Option RawCtxWholeOwner.Decrypted × RecordOwner Metadata) × Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((RawCtxChainOwner.rawReceive (ownerCalls reserve) decode raw).run owner).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [raw_owner_run] at supported
  by_cases empty : raw.isEmpty = true
  · simp only [empty, ite_true, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at supported
    subst result
    exact held
  · simp only [empty, Bool.false_eq_true, ite_false] at supported
    cases decoded : decode raw with
    | none =>
        simp only [decoded, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact held
    | some frame =>
        simp only [decoded] at supported
        by_cases valid : RawCtxReceive.ValidFrame owner.expectedSender owner.associatedData frame
        · simp only [valid, ite_true, ownerCalls, bind_pure_comp, StateT.run_map,
            simulateQ_map, support_map] at supported
          obtain ⟨actual, reached, rfl⟩ := supported
          exact receive_prefix crypto key kdf world stop direction ordinal owner.kernel frame.sequence
            ⟨raw, frame, owner.associatedData⟩ past before ctx held actual reached
        · simp only [valid, ite_false, StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at supported
          subst result
          exact held

private theorem send_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (sender : Std.U64) (plaintext : Pqxdh.Bytes)
    (owner : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.sendOwner calls sender plaintext).run owner =
      (if plaintext.isEmpty then pure (none, owner) else do
        let result ← calls.send owner.kernel ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩
        pure (result.2, {owner with kernel := result.1})) := rfl

/-- Empty sends remain pure refusal; every active seal/writer result retains the original advanced owner and complete native frame/Word marginal. -/
theorem owner_send_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, mapRecordOwner key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((RawCtxChainOwner.sendOwner (ownerCalls reserve) sender plaintext).run owner).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RawCtxChainOwner.sendOwner (nativeOwnerCalls setup codec reserve) sender plaintext).run
          (mapRecordOwner key owner)).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  rw [send_owner_run, send_owner_run]
  simp only [mapRecordOwner]
  by_cases empty : plaintext.isEmpty = true
  · simp only [empty, ite_true, StateT.run_pure, simulateQ_pure, map_pure]
  · simp only [empty, Bool.false_eq_true, ite_false, ownerCalls, nativeOwnerCalls,
      bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
    have law := send_kernel_source setup codec reserve world stop direction ordinal owner.kernel
      ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ past before ctx held
    have wrapped := congrArg (fun work => (fun result =>
      (((result.1.1.2, {mapRecordOwner (CellService.keyAt setup.source world (direction, ordinal)) owner with
        kernel := result.1.1.1}), result.1.2), result.2)) <$> work) law
    simpa only [Functor.map_map, mapRecordOwner] using wrapped

/-- Every actual empty or active send supplies its reached combined Prefix internally from the concrete kernel/writer callback. -/
theorem owner_send_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (owner : RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Option RawCtxSourceSend.Encrypted × RecordOwner Metadata) × Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((RawCtxChainOwner.sendOwner (ownerCalls reserve) sender plaintext).run owner).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [send_owner_run] at supported
  by_cases empty : plaintext.isEmpty = true
  · simp only [empty, ite_true, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at supported
    subst result
    exact held
  · simp only [empty, Bool.false_eq_true, ite_false, ownerCalls, bind_pure_comp,
      StateT.run_map, simulateQ_map, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    exact send_prefix RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key
      kdf world stop direction ordinal reserve owner.kernel
        ⟨plaintext, owner.expectedSender, sender, owner.associatedData⟩ past before ctx held actual reached

/-- The actual public mixed owner adapter preserves the original send/raw grammar, metadata and attempted-receive accounting. -/
noncomputable def ownerHandler (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec
      (StateT (RecordOwner Metadata) (StateT Frames (ServiceM n source P KemSK))) :=
  RawCtxChainOwner.ownerImpl (ownerCalls reserve) sender decode

/-- Every actual public owner query restores its complete original native owner/frame/Word marginal. All source and callback facts are discharged internally. -/
theorem owner_query_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, mapRecordOwner key result.1.1.1.2), result.1.1.2),
        projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((ownerHandler reserve sender decode query).run owner).run past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RawCtxChainOwner.ownerImpl (nativeOwnerCalls setup codec reserve) sender decode query).run
          (mapRecordOwner key owner)).run past).run (projectState key ctx.2.cache before)) := by
  cases query with
  | inl plaintext =>
      exact owner_send_source setup codec reserve world stop direction ordinal sender plaintext
        owner past before ctx held
  | inr raw =>
      exact owner_raw_source setup codec reserve world stop direction ordinal decode raw owner past before ctx held

/-- Every actual public owner query retains the complete changing Word/CTX Prefix from its SAME concrete support, with no caller body or poststate promise. -/
theorem owner_query_prefix
    (crypto : Pqxdh.Crypto) (key : CtxKey)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (owner : RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Metadata) × Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((ownerHandler reserve sender decode query).run owner).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | inl plaintext =>
      exact owner_send_prefix crypto key kdf world stop direction ordinal reserve sender plaintext
        owner past before ctx held result supported
  | inr raw =>
      exact owner_raw_prefix crypto key kdf world stop direction ordinal reserve decode raw
        owner past before ctx held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.RecordOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapRecordOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.mapRecordOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerCalls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerCalls
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeOwnerCalls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeOwnerCalls
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerHandler
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerCalls includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerCalls excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerHandler includes [
  BeaconcryptCore.Computational.RawCtxChainOwner.ownerImpl,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerCalls]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.ownerHandler excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kernel_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kernel_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_raw_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.owner_send_prefix]
