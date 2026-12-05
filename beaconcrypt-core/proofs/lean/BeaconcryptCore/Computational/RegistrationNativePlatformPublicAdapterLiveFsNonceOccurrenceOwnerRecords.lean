-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerCommands

/-! Actual record effects retain native private owners and provider state while physical record state changes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}

/-- Original World work retains the same native private owner list and complete provider state. -/
theorem record_world_owner_provider_frame (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 :=
  ⟨world_owner_frame work before result supported,
    congrArg Prod.fst (native_provider_frame _ before result supported)⟩

/-- Arbitrary original platform work retains native owners and provider while keeping every reached platform effect. -/
theorem record_platform_owner_provider_frame (work : StateT P ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 :=
  ⟨platform_owner_frame work before result supported,
    congrArg Prod.fst (native_provider_frame _ before result supported)⟩

/-- Two actual per-query frames compose on one full reached adaptive service result. -/
theorem record_service_owner_provider_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (frames : ∀ query before result, result ∈ support ((implementation query).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 :=
  ⟨service_owner_program implementation (fun query entering returned queried => (frames query entering returned queried).1)
      work before result supported,
    service_provider_program implementation (fun query entering returned queried => (frames query entering returned queried).2)
      work before result supported⟩


/-- Actual chain derivation updates its counted lower record state without changing private owners or provider. -/
theorem record_derive_owner_provider_frame (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive chain).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.Records.derive, StateT.run, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, rfl⟩

/-- Actual raw sealing keeps both native coordinates while retaining the real optional ciphertext and lower charge. -/
theorem record_rawseal_owner_provider_frame (decode : RawDecoder) (material : RawCtxSelectedMessageKey.Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : Option CtxRomRecord × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.rawSealWord decode material context plaintext).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.Records.rawSealWord, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have frames := record_world_owner_provider_frame _ before actual actualSupported
  rcases actual with ⟨reply, after⟩
  cases reply <;> exact frames

/-- Actual opening retains native owners/provider and the same current frame list on its full returned result. -/
theorem record_opening_owner_provider_frame
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.opening input).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.Records.opening, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_world_owner_provider_frame _ before actual actualSupported

/-- Actual reservation/writing keeps native owners/provider, including failed writes and the attempted-frame marker. -/
theorem record_writer_owner_provider_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) (past : Frames) (before : State n source P KemSK)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.writer reserve frame).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.Records.writer, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact record_platform_owner_provider_frame _ before actual actualSupported

/-- Every actual associated-data/refusal/seal/write branch retains the same native owners and provider. -/
theorem record_sealing_owner_provider_frame (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sealing decode reserve input).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.Records.sealing, StateT.run] at supported
  split at supported
  next admitted =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨head, headSupported, supported⟩ := supported
    have frame := record_rawseal_owner_provider_frame decode input.material _ input.context.plaintext before head headSupported
    cases found : head.1 with
    | none =>
      simp only [found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact frame
    | some record =>
      simp only [found] at supported
      have tailFrame := record_writer_owner_provider_frame reserve _ past head.2 result supported
      exact ⟨tailFrame.1.trans frame.1, tailFrame.2.trans frame.2⟩
  next refused =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩


/-- The same full local-state/service-state run retains native coordinates from internally supplied local steps. -/
theorem record_framed_owner_provider_program {ι S : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT S (ServiceM n source P KemSK)))
    (frames : ∀ query localState before result,
      result ∈ support (((implementation query).run localState).run before) →
      result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1)
    (work : OracleComp spec A) (localState : S) (before : State n source P KemSK)
    (result : (A × S) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ implementation work).run localState).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing localState before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, rfl⟩
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, nextLocal⟩, middle⟩, queried, continued⟩ := supported
    have head := frames query localState before ((reply, nextLocal), middle) queried
    have tailFrame := ih reply nextLocal middle result continued
    exact ⟨tailFrame.1.trans head.1, tailFrame.2.trans head.2⟩

private theorem frame_derive_owner_provider (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : Frames) (before : State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.frameDerive chain).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.Records.frameDerive, StateT.run_lift, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, actualSupported, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact record_derive_owner_provider_frame chain before actual actualSupported

private theorem receive_label_owner_provider (query : (Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receiveLabels query).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  cases query with
  | inl chain => exact frame_derive_owner_provider chain past before result supported
  | inr pending =>
    cases found : Component.Records.recordArguments pending with
    | none =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
    | some input =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact record_opening_owner_provider_frame input past before actual actualSupported

private theorem send_label_owner_provider (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sendLabels decode reserve query).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 := by
  cases query with
  | inl chain => exact frame_derive_owner_provider chain past before result supported
  | inr pending =>
    simp only [Component.Records.sendLabels, Component.Records.sendSeal, StateT.run_map, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact record_sealing_owner_provider_frame decode reserve _ past before actual actualSupported

/-- Complete actual receive retains native owners/provider with both returned chains, optional plaintext and real frames. -/
theorem record_receive_owner_provider_frame (entry : Kernel) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receive entry target context).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 :=
  record_framed_owner_provider_program Component.Records.receiveLabels receive_label_owner_provider
    (RawCtxChainReceive.execute entry target context) past before result supported

/-- Complete actual send retains native owners/provider even on None, with the same committed next kernel and attempted frames. -/
theorem record_send_owner_provider_frame (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    result.2.1.1.beacons = before.1.1.beacons ∧ result.2.1.2.1 = before.1.2.1 :=
  record_framed_owner_provider_program (Component.Records.sendLabels decode reserve) (send_label_owner_provider decode reserve)
    (RawCtxChainSend.execute entry context) past before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_service_owner_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_service_owner_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_framed_owner_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_framed_owner_provider_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_owner_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_owner_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_owner_provider_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_owner_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.native_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_owner_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.native_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_service_owner_provider_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_owner_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_world_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_rawseal_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_writer_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_receive_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_framed_owner_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_opening_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_owner_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_framed_owner_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_derive_owner_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_sealing_owner_provider_frame]
