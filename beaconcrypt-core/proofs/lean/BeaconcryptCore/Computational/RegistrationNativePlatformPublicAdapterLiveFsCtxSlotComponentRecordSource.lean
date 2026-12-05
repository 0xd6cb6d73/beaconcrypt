-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordFlow

/-! The complete original receive/send drivers use the exact supported callback states. Material replies and complete native frames/Word are restored together; final CTX is explicitly projected out, while its actual changing Prefix is threaded internally through every continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive RawCtxMaterialInterpretation
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

private theorem mapped_supported_bind {A B C : Type} (head : ProbComp A) (other : ProbComp B)
    (project : A → B) (left : A → ProbComp C) (right : B → ProbComp C)
    (head_eq : project <$> head = other)
    (suffix : ∀ actual ∈ support head, left actual = right (project actual)) :
    head >>= left = other >>= right := by
  rw [← head_eq, bind_map_left]
  exact OracleComp.bind_congr_of_forall_mem_support head suffix

/-- Every original receive skip/open continuation restores its complete native result/frame/Word marginal at keyAt. The SAME supported callback supplies the reached Prefix internally, without a caller callback, nonce, reply, source or poststate certificate. -/
theorem receive_flow_program_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (effect : RawCtxChainReceive.Effect RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (before : FlowState n source P KemSK)
    (held : FlowPrefix (CellService.keyAt kdf world (direction, ordinal)) before) :
    let key := CellService.keyAt kdf world (direction, ordinal)
    (fun result => ((mapRefined (RawCtxSelectedMessageKey.interpret key) result.1.1, result.1.2),
        projectFlow key result.2)) <$>
      (simulateQ (interpretedReceive setup.source.crypto key kdf world stop direction ordinal)
        (RawCtxChainReceive.program effect)).run before =
      (simulateQ (nativeReceiveInterpretation setup codec reserve kdf world stop)
        (RawCtxChainReceive.program (RawCtxChainMaterialMap.receiveEffect
          (RawCtxSelectedMessageKey.interpret key) effect))).run (projectFlow key before) := by
  dsimp only
  generalize ranked : RawCtxChainReceive.effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect before with
  | h depth ih =>
      cases effect with
      | rejected entry context =>
          simp only [RawCtxChainMaterialMap.receiveEffect, RawCtxChainReceive.program,
            simulateQ_pure, StateT.run_pure, map_pure, projectFlow]
      | openRequested pending =>
          simp only [RawCtxChainMaterialMap.receiveEffect, RawCtxChainReceive.program,
            bind_pure_comp, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]
          have law := receive_open_query_source setup codec reserve
            (CellService.keyAt kdf world (direction, ordinal)) kdf world stop direction ordinal pending before held
          have wrapped := congrArg (fun work => (fun result =>
            (RawCtxChainReceive.normalFinish (RawCtxInterpretedOpening.mapOpening
              (RawCtxSelectedMessageKey.interpret (CellService.keyAt kdf world (direction, ordinal))) pending)
                result.1, result.2)) <$> work) law
          simp only [Functor.map_map, Prod.map_def, id_eq, RawCtxChainMaterialMap.receive_normalFinish] at wrapped ⊢
          exact wrapped
      | kdfRequested pending =>
          simp only [RawCtxChainMaterialMap.receiveEffect, RawCtxChainReceive.program,
            simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
          apply mapped_supported_bind _ _
            (Prod.map (Prod.map id (RawCtxSelectedMessageKey.interpret
              (CellService.keyAt kdf world (direction, ordinal))))
                (projectFlow (CellService.keyAt kdf world (direction, ordinal))))
          · exact receive_kdf_source setup codec reserve kdf world stop direction ordinal pending.request before
          · intro actual supported
            have reached := interpreted_receive_prefix setup.source.crypto
              (CellService.keyAt kdf world (direction, ordinal)) kdf world stop direction ordinal
                (.inl pending.request) before held actual supported
            simp only [Prod.map_def, id_eq]
            rw [RawCtxChainMaterialMap.receive_normalResume]
            exact ih _ (ranked ▸ RawCtxChainReceive.normalResume_rank pending actual.1)
              (RawCtxChainReceive.normalResume pending actual.1) actual.2 reached rfl

/-- Actual receive admission and every complete skip/open continuation restore the original complete native result and state at the SAME selected coordinate. No caller program or callback premise is supplied. -/
theorem receive_flow_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (before : FlowState n source P KemSK)
    (held : FlowPrefix (CellService.keyAt kdf world (direction, ordinal)) before) :
    let key := CellService.keyAt kdf world (direction, ordinal)
    (fun result => ((mapRefined (RawCtxSelectedMessageKey.interpret key) result.1.1, result.1.2),
        projectFlow key result.2)) <$>
      (simulateQ (interpretedReceive setup.source.crypto key kdf world stop direction ordinal)
        (RawCtxChainReceive.execute entry target context)).run before =
      (simulateQ (nativeReceiveInterpretation setup codec reserve kdf world stop)
        (RawCtxChainReceive.execute (mapRefined (RawCtxSelectedMessageKey.interpret key) entry)
          target context)).run (projectFlow key before) := by
  simpa only [RawCtxChainReceive.execute, RawCtxChainMaterialMap.receive_normalBegin] using
    receive_flow_program_source setup codec reserve kdf world stop direction ordinal
      (RawCtxChainReceive.normalBegin entry target context) before held

/-- The complete actual send restores the original advanced kernel even when its unfiltered sealing/writer callback fails. Reached Prefix is derived internally from the SAME KDF support; no nonce, reply or body certificate is required. -/
theorem send_flow_program_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (start : RawCtxChainSend.Start RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (before : FlowState n source P KemSK)
    (held : FlowPrefix (CellService.keyAt setup.source world (direction, ordinal)) before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => ((mapRefined (RawCtxSelectedMessageKey.interpret key) result.1.1, result.1.2),
        projectFlow key result.2)) <$>
      (simulateQ (interpretedSend setup.source.crypto key setup.source world stop direction ordinal reserve)
        (RawCtxChainSend.program start)).run before =
      (simulateQ (nativeSendInterpretation setup codec reserve setup.source world stop)
        (RawCtxChainSend.program (RawCtxChainMaterialMap.sendStart
          (RawCtxSelectedMessageKey.interpret key) start))).run (projectFlow key before) := by
  dsimp only
  cases start with
  | exhausted entry context =>
      simp only [RawCtxChainMaterialMap.sendStart, RawCtxChainSend.program,
        simulateQ_pure, StateT.run_pure, map_pure, projectFlow]
  | requested pending =>
      simp only [RawCtxChainMaterialMap.sendStart, RawCtxChainSend.program, bind_pure_comp,
        simulateQ_bind, simulateQ_map, simulateQ_spec_query, StateT.run_bind, StateT.run_map,
        map_bind, Functor.map_map]
      apply mapped_supported_bind _ _
        (Prod.map (Prod.map id (RawCtxSelectedMessageKey.interpret
          (CellService.keyAt setup.source world (direction, ordinal))))
            (projectFlow (CellService.keyAt setup.source world (direction, ordinal))))
      · exact send_kdf_source setup codec reserve setup.source world stop direction ordinal pending.request before
      · intro actual supported
        have reached := interpreted_send_prefix setup.source.crypto
          (CellService.keyAt setup.source world (direction, ordinal)) setup.source world stop direction ordinal
            reserve (.inl pending.request) before held actual supported
        simp only [Prod.map_def, id_eq]
        rw [RawCtxChainMaterialMap.send_ready]
        have law := send_seal_query_source setup codec reserve
          (CellService.keyAt setup.source world (direction, ordinal)) world stop direction ordinal
            (RawCtxChainSend.ready pending actual.1) actual.2 reached
        have wrapped := congrArg (fun work => (fun result =>
          (((RawCtxChainMaterialMap.sendSeal
            (RawCtxSelectedMessageKey.interpret (CellService.keyAt setup.source world (direction, ordinal)))
              (RawCtxChainSend.ready pending actual.1)).advanced, result.1), result.2)) <$> work) law
        simp only [Functor.map_map, Prod.map_def, id_eq, RawCtxChainMaterialMap.sendSeal] at wrapped ⊢
        exact wrapped

/-- Actual send admission and its entire original callback sequence restore the complete native result/frame/Word marginal. All selected nonces, aliases, refusals and failed-send advancement are included. -/
theorem send_flow_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (context : RawCtxSourceSend.SealContext) (before : FlowState n source P KemSK)
    (held : FlowPrefix (CellService.keyAt setup.source world (direction, ordinal)) before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => ((mapRefined (RawCtxSelectedMessageKey.interpret key) result.1.1, result.1.2),
        projectFlow key result.2)) <$>
      (simulateQ (interpretedSend setup.source.crypto key setup.source world stop direction ordinal reserve)
        (RawCtxChainSend.execute entry context)).run before =
      (simulateQ (nativeSendInterpretation setup codec reserve setup.source world stop)
        (RawCtxChainSend.execute (mapRefined (RawCtxSelectedMessageKey.interpret key) entry) context)).run
          (projectFlow key before) := by
  simpa only [RawCtxChainSend.execute, RawCtxChainMaterialMap.send_normalBegin] using
    send_flow_program_source setup codec reserve world stop direction ordinal
      (RawCtxChainSend.normalBegin entry context) before held

/-- The literal actual receive runtime restores the original complete native result/frame/Word marginal. Full changing CTX and Prefix are retained separately by the actual receive preservation theorem. -/
theorem receive_kernel_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt kdf world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt kdf world (direction, ordinal)
    (fun result => (((mapRefined (RawCtxSelectedMessageKey.interpret key) result.1.1.1.1,
        result.1.1.1.2), result.1.1.2), projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells kdf world stop direction ordinal)
          (((receive entry target context).run past).run before))).run ctx =
      simulateQ (CellService.impl kdf world stop + CellService.coins)
        (((nativeReceive setup codec reserve (mapRefined (RawCtxSelectedMessageKey.interpret key) entry)
          target context).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  have law := receive_flow_source setup codec reserve kdf world stop direction ordinal
    entry target context ((past, before), ctx) held
  dsimp only [interpretedReceive, nativeReceiveInterpretation] at law
  rw [Component.Aux.program_run,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run] at law
  have wrapped := congrArg (fun work => (fun result => ((result.1, result.2.1), result.2.2)) <$> work) law
  simpa only [receive, nativeReceive, projectFlow, Functor.map_map, id_map'] using wrapped

/-- The literal actual send runtime restores the original complete native advanced kernel/frame/Word marginal on every optional sealing/writer outcome. The fixed Envelope and source key are supplied internally, with no nonce or caller source condition. -/
theorem send_kernel_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((mapRefined (RawCtxSelectedMessageKey.interpret key) result.1.1.1.1,
        result.1.1.1.2), result.1.1.2), projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          (((send RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve entry context).run
            past).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        (((nativeSend setup codec reserve (mapRefined (RawCtxSelectedMessageKey.interpret key) entry)
          context).run past).run (projectState key ctx.2.cache before)) := by
  dsimp only
  have law := send_flow_source setup codec reserve world stop direction ordinal entry context ((past, before), ctx) held
  dsimp only [interpretedSend, nativeSendInterpretation] at law
  rw [Component.Aux.program_run,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Aux.native_program_run] at law
  have wrapped := congrArg (fun work => (fun result => ((result.1, result.2.1), result.2.2)) <$> work) law
  simpa only [send, nativeSend, projectFlow, Functor.map_map, id_map'] using wrapped

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kernel_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kernel_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kdf_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_open_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_receive_prefix,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kdf_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_seal_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.interpreted_send_prefix,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_program_source,
  BeaconcryptCore.Computational.RawCtxChainMaterialMap.receive_normalBegin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_program_source,
  BeaconcryptCore.Computational.RawCtxChainMaterialMap.send_normalBegin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_kernel_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.receive_flow_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_kernel_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.send_flow_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Aux.program_run]
