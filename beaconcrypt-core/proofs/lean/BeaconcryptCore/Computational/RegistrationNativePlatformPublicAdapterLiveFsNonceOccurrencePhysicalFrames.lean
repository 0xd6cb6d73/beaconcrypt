-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhysicalAllowance

/-! Real lower record callbacks preserve the physical server and owner kernels while retaining their actual primitive, cache, platform, frame and optional-reply effects. These same-result frames are internal ingredients of physical allowance accounting, never final caller certificates. -/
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
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage (Server)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E : Type}

/-- The actual physical record tables are separate from frontend native owners and provider handles. -/
def physicalTables (before : State n source P KemSK) : Option (Server Kernel) × List (Phase Kernel) :=
  (before.1.1.server.world.world.server, before.1.1.server.world.world.owners)

/-- Exact world-table frames transport over the actual full worldWork rejoin. -/
theorem physical_world_frame (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK)
    (frame : ∀ actual, actual ∈ support (work.run before.1.1.server.world.world) →
      (actual.2.server, actual.2.owners) = physicalTables before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) :
    physicalTables result.2 = physicalTables before := by
  rw [world_work_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  exact frame actual reached

/-- Actual counted derivation retains both physical tables and its complete cell reply. -/
theorem physical_derive_frame (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH) (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.derive chain).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.Records.derive, StateT.run, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

/-- Actual raw sealing changes original accounting at the reached record, retaining the physical tables even on None. -/
theorem physical_rawseal_frame (decode : RawDecoder) (material : RawCtxSelectedMessageKey.Slot)
    (context : CtxRecordContext) (plaintext : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : Option CtxRomRecord × State n source P KemSK)
    (supported : result ∈ support ((Component.Records.rawSealWord decode material context plaintext).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.Records.rawSealWord, StateT.run, support_map] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  have actualFrame := physical_world_frame (recordSealWorld decode material context plaintext) before (by
    intro reached supported
    simp only [recordSealWorld, StateT.run, mem_support_bind_iff] at supported
    obtain ⟨reply, _, returned⟩ := supported
    simp only [support_pure, Set.mem_singleton_iff] at returned
    subst reached
    cases reply <;> rfl) actual queried
  rcases actual with ⟨reply, after⟩
  cases reply <;> exact actualFrame

/-- Every actual reservation/writer result retains physical kernels, including failed writes and all attempted frames. -/
theorem physical_writer_frame (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) (past : Frames) (before : State n source P KemSK)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.writer reserve frame).run past).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.Records.writer, platformWork, nativeWork, StateT.run, support_map] at supported
  obtain ⟨actual, ⟨native, ⟨platform, _, rfl⟩, rfl⟩, rfl⟩ := supported
  rfl

/-- The literal opening keeps both physical tables across parsing, AD refusal and actual optional opening outcomes. -/
theorem physical_opening_frame
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.opening input).run past).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.Records.opening, StateT.run, support_map] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  apply physical_world_frame (Component.Records.openingWorld input) before _ actual queried
  intro reached supported
  simp only [Component.Records.openingWorld, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨reply, _, returned⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst reached
  cases parsed : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => rfl
  | some slices =>
    by_cases admitted : input.context.associatedData.length = 151
    · simp only [dite_eq_left admitted]
      rfl
    · simp only [dite_eq_right admitted]
      rfl

/-- Every actual associated-data/refusal/seal/write branch retains the same physical tables. -/
theorem physical_sealing_frame (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input RawCtxSelectedMessageKey.Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sealing decode reserve input).run past).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.Records.sealing, StateT.run] at supported
  split at supported
  next admitted =>
    rw [mem_support_bind_iff] at supported
    obtain ⟨head, headSupported, supported⟩ := supported
    have frame := physical_rawseal_frame decode input.material _ input.context.plaintext before head headSupported
    cases found : head.1 with
    | none =>
      simp only [found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact frame
    | some record =>
      simp only [found] at supported
      have tailFrame := physical_writer_frame reserve _ past head.2 result supported
      exact tailFrame.trans frame
  next refused =>
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl


/-- The same full local-state/service-state run retains physical tables from internally supplied local steps. -/
theorem physical_framed_program {ι S : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (StateT S (ServiceM n source P KemSK)))
    (frames : ∀ query localState before result,
      result ∈ support (((implementation query).run localState).run before) →
      physicalTables result.2 = physicalTables before)
    (work : OracleComp spec A) (localState : S) (before : State n source P KemSK)
    (result : (A × S) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ implementation work).run localState).run before)) :
    physicalTables result.2 = physicalTables before := by
  induction work using OracleComp.inductionOn generalizing localState before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨⟨reply, nextLocal⟩, middle⟩, queried, continued⟩ := supported
    have head := frames query localState before ((reply, nextLocal), middle) queried
    have tailFrame := ih reply nextLocal middle result continued
    exact tailFrame.trans head

private theorem frame_derive_physical (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : Frames) (before : State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.frameDerive chain).run past).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.Records.frameDerive, StateT.run_lift, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff] at supported
  obtain ⟨actual, actualSupported, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact physical_derive_frame chain before actual actualSupported

private theorem receive_label_physical (query : (Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Component.Records.ReceiveLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receiveLabels query).run past).run before)) :
    physicalTables result.2 = physicalTables before := by
  cases query with
  | inl chain => exact frame_derive_physical chain past before result supported
  | inr pending =>
    cases found : Component.Records.recordArguments pending with
    | none =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | some input =>
      simp only [Component.Records.receiveLabels, Component.Records.receiveOpen, found,
        StateT.run_map, support_map] at supported
      obtain ⟨actual, actualSupported, rfl⟩ := supported
      exact physical_opening_frame input past before actual actualSupported

private theorem send_label_physical (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : (Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Domain)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Component.Records.SendLabelSpec RawCtxSelectedMessageKey.Slot).Range query × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.sendLabels decode reserve query).run past).run before)) :
    physicalTables result.2 = physicalTables before := by
  cases query with
  | inl chain => exact frame_derive_physical chain past before result supported
  | inr pending =>
    simp only [Component.Records.sendLabels, Component.Records.sendSeal, StateT.run_map, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    exact physical_sealing_frame decode reserve _ past before actual actualSupported

/-- Complete actual receive retains both physical tables with both returned chains, optional plaintext and real frames. -/
theorem physical_record_receive_frame (entry : Kernel) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.receive entry target context).run past).run before)) :
    physicalTables result.2 = physicalTables before :=
  physical_framed_program Component.Records.receiveLabels receive_label_physical
    (RawCtxChainReceive.execute entry target context) past before result supported

/-- Complete actual send retains both physical tables even on None, with the same committed next kernel and attempted frames. -/
theorem physical_record_send_frame (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    physicalTables result.2 = physicalTables before :=
  physical_framed_program (Component.Records.sendLabels decode reserve) (send_label_physical decode reserve)
    (RawCtxChainSend.execute entry context) past before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_derive_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_derive_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_rawseal_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_rawseal_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_writer_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_writer_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_opening_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_opening_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_sealing_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_sealing_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_framed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_framed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_receive_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_receive_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_send_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_send_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState.server]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.world_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_derive_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_rawseal_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_writer_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_opening_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_sealing_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_rawseal_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_framed_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physicalTables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_receive_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_framed_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_send_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_framed_program]
