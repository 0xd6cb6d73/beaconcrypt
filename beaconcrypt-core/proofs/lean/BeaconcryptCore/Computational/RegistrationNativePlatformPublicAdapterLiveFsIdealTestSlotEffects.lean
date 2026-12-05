-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels

/-! Concrete primitive callbacks preserve all public kernel getters and native root handles. The complete original send and receive programs compose these actual facts before owner publication; arbitrary platform outcomes and all optional seal/opening results remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}

/-- Public kernel getters, physical record tables, frontend routes and native root handles are retained together. -/
def SameKernels (after before : Native n source P) : Prop :=
  after.roots = before.roots ∧ (∀ owner, kernel owner after = kernel owner before) ∧
    after.server.world.world.server = before.server.world.world.server ∧
    after.server.world.world.owners = before.server.world.world.owners ∧ after.beacons = before.beacons

variable {reference : Native n source P}

/-- The uniform mask retains every public kernel lookup and the native root handles. -/
theorem mask (before : Native n source P) : SameKernels (maskNative before) reference ↔ SameKernels before reference := Iff.rfl

/-- The actual Get returns and stores the same kernel-bearing masked Native. -/
theorem get_native (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : Native n source P × State n source P KemSK)
    (reached : result ∈ support (getNative.run before)) :
    SameKernels result.1 reference ∧ SameKernels result.2.1.1 reference := by
  rw [get_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨held, held⟩

/-- The actual Put stores the supplied Native kernel table, keeping the reached provider and root cache. -/
theorem put_native (after : Native n source P) (held : SameKernels after reference) (before : State n source P KemSK)
    (result : Unit × State n source P KemSK)
    (reached : result ∈ support ((putNative after).run before)) : SameKernels result.2.1.1 reference := by
  rw [put_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

/-- Arbitrary platform work changes no installed public kernel or native root handle, including all failure poststates. -/
theorem platform (work : StateT P ProbComp A) (before : State n source P KemSK)
    (held : SameKernels before.1.1 reference) (result : A × State n source P KemSK)
    (reached : result ∈ support ((platformWork work).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [platformWork, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact held

private theorem derive_floor (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) × State n source P KemSK)
    (reached : result ∈ support ((derive chain).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [derive, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact held

private theorem opening_word (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : Option Pqxdh.Bytes × State n source P KemSK)
    (reached : result ∈ support ((openingWord input).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [openingWord, worldWork, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  dsimp only [openingWorld, StateT.run] at called
  simp only [bind_pure_comp, support_map] at called
  obtain ⟨reply, _, rfl⟩ := called
  cases decoded : RawCtxFrameDecoding.fromPayload input.context.frame.payload with
  | none => simpa only [decoded] using held
  | some slices =>
      by_cases admitted : input.context.associatedData.length = 151
      · simpa only [decoded, admitted, _root_.dite_true, afterRawOpening, SameKernels, kernel] using held
      · simpa only [decoded, admitted, _root_.dite_false] using held

private theorem writer_floor (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) (past : Frames) (before : State n source P KemSK)
    (held : SameKernels before.1.1 reference)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (reached : result ∈ support (((writer reserve frame).run past).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [writer, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact platform (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before held actual called

private theorem opening_floor (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (reached : result ∈ support (((opening input).run past).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [opening, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact opening_word input before held actual called

private theorem receive_open (pending : RawCtxInterpretedOpening.Opening
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × Frames) × State n source P KemSK)
    (reached : result ∈ support (((receiveOpen pending).run past).run before)) : SameKernels result.2.1.1 reference := by
  cases selected : recordArguments pending with
  | none =>
      simp only [receiveOpen, selected, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | some input =>
      simp only [receiveOpen, selected, StateT.run_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact opening_floor input past before held actual called

private theorem seal_word (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : Option CtxRomRecord × State n source P KemSK)
    (reached : result ∈ support ((recordSealWord decode material context plaintext).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [recordSealWord, worldWork, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  dsimp only [recordSealWorld, StateT.run] at called
  simp only [bind_pure_comp, support_map] at called
  obtain ⟨reply, _, rfl⟩ := called
  cases reply with
  | none => exact held
  | some record => simpa only [afterRecordSeal, SameKernels, kernel] using held

private theorem raw_seal (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : Option CtxRomRecord × State n source P KemSK)
    (reached : result ∈ support ((rawSealWord decode material context plaintext).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [rawSealWord, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have current := seal_word decode material context plaintext before held actual called
  cases selected : actual.1 with
  | none => simpa only [selected] using current
  | some record => simpa only [selected, ordinarySealCharge, replaceRecord, SameKernels, kernel] using current

private theorem sealing_floor (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (reached : result ∈ support (((sealing decode reserve input).run past).run before)) : SameKernels result.2.1.1 reference := by
  dsimp only [sealing, StateT.run] at reached
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [admitted, _root_.dite_true, mem_support_bind_iff] at reached
    obtain ⟨head, entered, continued⟩ := reached
    have current := raw_seal decode input.material (rawSealContext input.sequence input.context admitted)
      input.context.plaintext before held head entered
    cases selected : head.1 with
    | none =>
        simp only [selected, support_pure, Set.mem_singleton_iff] at continued
        subst result
        exact current
    | some record =>
        simp only [selected] at continued
        exact writer_floor reserve ⟨input.sequence, input.context.senderId, record.encode⟩ past head.2 current result continued
  · simp only [admitted, _root_.dite_false, support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact held

private theorem send_seal (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : (Option RawCtxSourceSend.Encrypted × Frames) × State n source P KemSK)
    (reached : result ∈ support (((sendSeal decode reserve pending).run past).run before)) : SameKernels result.2.1.1 reference := by
  simp only [sendSeal, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact sealing_floor decode reserve ⟨pending.material, pending.sequence, pending.context⟩ past before held actual called

private theorem program_holds {J I S B : Type} {spec : OracleSpec J} {base : OracleSpec I}
    (implementation : QueryImpl spec (StateT S (OracleComp base))) (holds : S → Prop)
    (step : ∀ query before, holds before → ∀ result ∈ support ((implementation query).run before), holds result.2)
    (work : OracleComp spec B) (before : S) (initial : holds before) (result : B × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact initial
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind] at reached
      rw [mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (step query before initial middle called) result continued

private theorem nested_holds {J B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT Frames (ServiceM n source P KemSK)))
    (step : ∀ query past before, SameKernels before.1.1 reference →
      ∀ result ∈ support (((implementation query).run past).run before), SameKernels result.2.1.1 reference)
    (work : OracleComp spec B) (past : Frames) (before : State n source P KemSK)
    (initial : SameKernels before.1.1 reference) (result : (B × Frames) × State n source P KemSK)
    (reached : result ∈ support (((simulateQ implementation work).run past).run before)) :
    SameKernels result.2.1.1 reference := by
  have flatStep : ∀ query current, SameKernels current.2.1.1 reference →
      ∀ actual ∈ support ((implementation.flattenStateT query).run current), SameKernels actual.2.2.1.1 reference := by
    intro query current held actual supported
    change actual ∈ support ((fun original => (original.1.1, (original.1.2, original.2))) <$>
      ((implementation query).run current.1).run current.2) at supported
    rw [support_map] at supported
    obtain ⟨original, called, rfl⟩ := supported
    exact step query current.1 current.2 held original called
  apply program_holds implementation.flattenStateT (fun current => SameKernels current.2.1.1 reference)
    flatStep work (past, before) initial (result.1.1, (result.1.2, result.2))
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
  exact ⟨result, reached, rfl⟩

private theorem frame_derive (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × RawCtxSelectedMessageKey.Slot) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((frameDerive chain).run past).run before)) : SameKernels result.2.1.1 reference := by
  simp only [frameDerive, StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact derive_floor chain before held actual called

/-- The actual complete adaptive receive driver supplies every reached native-table input internally. -/
theorem receive_tables (kernel : Kernel) (target : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : ((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((receive kernel target context).run past).run before)) : SameKernels result.2.1.1 reference := by
  apply nested_holds receiveLabels ?_ (RawCtxChainReceive.execute kernel target context) past before held result reached
  intro query prior current initial actual called
  cases query with
  | inl chain => exact frame_derive chain prior current initial actual called
  | inr pending => exact receive_open pending prior current initial actual called

/-- The actual complete send driver retains the public native kernel table through every typed derive/seal/writer outcome. -/
theorem send_tables (decode : RawDecoder) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (kernel : Kernel) (context : RawCtxSourceSend.SealContext) (past : Frames) (before : State n source P KemSK)
    (held : SameKernels before.1.1 reference)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (reached : result ∈ support (((send decode reserve kernel context).run past).run before)) : SameKernels result.2.1.1 reference := by
  apply nested_holds (sendLabels decode reserve) ?_ (RawCtxChainSend.execute kernel context) past before held result reached
  intro query prior current initial actual called
  cases query with
  | inl chain => exact frame_derive chain prior current initial actual called
  | inr pending => exact send_seal decode reserve pending prior current initial actual called


variable {Metadata : Type}

private theorem send_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (sender : Std.U64) (plaintext : Pqxdh.Bytes)
    (original : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.sendOwner calls sender plaintext).run original =
      (if plaintext.isEmpty then pure (none, original) else do
        let result ← calls.send original.kernel ⟨plaintext, original.expectedSender, sender, original.associatedData⟩
        pure (result.2, {original with kernel := result.1})) := rfl

private theorem raw_owner_run {K M : Type} {m : Type → Type} [Monad m]
    (calls : RawCtxChainOwner.Calls K m) (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (original : RawCtxChainOwner.State K M) :
    (RawCtxChainOwner.rawReceive calls decode raw).run original =
      (if raw.isEmpty then pure (RawCtxChainOwner.publish original (original.kernel, .None)) else
      match decode raw with
      | none => pure (RawCtxChainOwner.publish original (original.kernel, .None))
      | some frame => if RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame then do
          let result ← calls.receive original.kernel frame.sequence ⟨raw, frame, original.associatedData⟩
          pure (RawCtxChainOwner.publish original result)
        else pure (RawCtxChainOwner.publish original (original.kernel, .None))) := rfl

/-- The actual owner controller retains its directional kernel alignment and unchanged native kernel storage jointly through every rejection and callback result. -/
theorem owner_kernel_and_tables (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (original : RecordOwner Metadata) (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (aligned : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction original.kernel)
    (past : Frames) (before : State n source P KemSK) (held : SameKernels before.1.1 reference)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Metadata) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((ownerHandler reserve sender decode query).run original).run past).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt direction result.1.1.2.kernel ∧ SameKernels result.2.1.1 reference := by
  cases query with
  | inl plaintext =>
      change result ∈ support ((((RawCtxChainOwner.sendOwner (ownerCalls reserve) sender plaintext).run original).run past).run before) at reached
      rw [send_owner_run] at reached
      by_cases empty : plaintext.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact ⟨aligned, held⟩
      · simp only [empty,
          Bool.false_eq_true, ite_false, ownerCalls, bind_pure_comp, StateT.run_map, support_map] at reached
        obtain ⟨actual, called, rfl⟩ := reached
        exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_kernel_at
          RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve direction original.kernel _ aligned past before actual called,
          send_tables RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve original.kernel _ past before held actual called⟩
  | inr raw =>
      change result ∈ support ((((RawCtxChainOwner.rawReceive (ownerCalls reserve) decode raw).run original).run past).run before) at reached
      rw [raw_owner_run] at reached
      by_cases empty : raw.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact ⟨aligned, held⟩
      · cases decoded : decode raw with
        | none =>
            simp only [empty,
              Bool.false_eq_true, ite_false, decoded, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            exact ⟨aligned, held⟩
        | some frame =>
            by_cases valid : RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, ite_true, ownerCalls, bind_pure_comp,
                StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_kernel_at direction original.kernel frame.sequence _ aligned past before actual called,
                receive_tables original.kernel frame.sequence _ past before held actual called⟩
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact ⟨aligned, held⟩


/-- The actual mixed owner controller supplies every reached native public kernel table through all rejection and callback branches. -/
theorem owner_tables (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (original : RecordOwner Metadata) (past : Frames) (before : State n source P KemSK)
    (held : SameKernels before.1.1 reference)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Metadata) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((ownerHandler reserve sender decode query).run original).run past).run before)) :
    SameKernels result.2.1.1 reference := by
  cases query with
  | inl plaintext =>
      change result ∈ support ((((RawCtxChainOwner.sendOwner (ownerCalls reserve) sender plaintext).run original).run past).run before) at reached
      rw [send_owner_run] at reached
      by_cases empty : plaintext.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact held
      · simp only [empty,
          Bool.false_eq_true, ite_false, ownerCalls, bind_pure_comp, StateT.run_map, support_map] at reached
        obtain ⟨actual, called, rfl⟩ := reached
        exact send_tables RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve original.kernel _ past before held actual called
  | inr raw =>
      change result ∈ support ((((RawCtxChainOwner.rawReceive (ownerCalls reserve) decode raw).run original).run past).run before) at reached
      rw [raw_owner_run] at reached
      by_cases empty : raw.isEmpty = true
      · simp only [empty,
          ite_true, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
        subst result
        exact held
      · cases decoded : decode raw with
        | none =>
            simp only [empty,
              Bool.false_eq_true, ite_false, decoded, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
            subst result
            exact held
        | some frame =>
            by_cases valid : RawCtxReceive.ValidFrame original.expectedSender original.associatedData frame
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, ite_true, ownerCalls, bind_pure_comp,
                StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              exact receive_tables original.kernel frame.sequence _ past before held actual called
            · simp only [empty,
                Bool.false_eq_true, ite_false, decoded, valid, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact held


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.SameKernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.SameKernels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.put_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.put_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.receive_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.receive_tables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.send_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.send_tables

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.send_kernel_at,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotKernels.receive_kernel_at,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.send_tables,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.receive_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.receive_tables includes [
  BeaconcryptCore.Computational.RawCtxChainReceive.execute]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.send_tables includes [
  BeaconcryptCore.Computational.RawCtxChainSend.execute]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.send_tables,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.receive_tables]
