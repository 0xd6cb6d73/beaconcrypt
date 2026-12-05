-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters

/-! Native masks, actual platform work and ordinary record primitive callbacks retain the installed Server peer floor. Their private accounting, reached platform and complete typed Cell/CTX replies remain unrestricted; none installs a Server peer. The complete concrete controllers must supply these actual callback facts internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A : Type}

/-- The actual uniform mask leaves the complete Server peer table unchanged. -/
theorem mask (before : Native n source P) : ServerFloorH (maskNative before) ↔ ServerFloorH before := Iff.rfl

/-- The actual Get returns and stores the same floor-bearing masked Native. -/
theorem get_native (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Native n source P × State n source P KemSK)
    (reached : result ∈ support (getNative.run before)) :
    ServerFloorH result.1 ∧ ServerFloorH result.2.1.1 := by
  rw [get_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact ⟨held, held⟩

/-- The actual Put preserves the supplied Native floor while keeping the reached provider and root cache. -/
theorem put_native (after : Native n source P) (held : ServerFloorH after) (before : State n source P KemSK)
    (result : Unit × State n source P KemSK)
    (reached : result ∈ support ((putNative after).run before)) : ServerFloorH result.2.1.1 := by
  rw [put_native_run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

/-- Arbitrary actual platform work changes no installed Server kernel, including every returned failure poststate. -/
theorem platform (work : StateT P ProbComp A) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1) (result : A × State n source P KemSK)
    (reached : result ∈ support ((platformWork work).run before)) : ServerFloorH result.2.1.1 := by
  dsimp only [platformWork, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact held

/-- Actual ordinary chain derivation charges only its primitive metadata and retains every Server peer. -/
theorem derive_floor (chain : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH × Slot) × State n source P KemSK)
    (reached : result ∈ support ((derive chain).run before)) : ServerFloorH result.2.1.1 := by
  dsimp only [derive, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact held

/-- Actual compound opening changes only original primitive metadata, for every typed reply and decoded-shape branch. -/
theorem opening_word (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option Pqxdh.Bytes × State n source P KemSK)
    (reached : result ∈ support ((openingWord input).run before)) : ServerFloorH result.2.1.1 := by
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
      · simpa only [decoded, admitted, _root_.dite_true, afterRawOpening, ServerFloorH, kernel] using held
      · simpa only [decoded, admitted, _root_.dite_false] using held

/-- The actual ordinary frame writer retains Server storage for every reservation result and complete reached platform state. -/
theorem writer_floor (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (frame : RawCtxReceive.DecodedFrame) (past : Frames) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (reached : result ∈ support (((writer reserve frame).run past).run before)) : ServerFloorH result.2.1.1 := by
  dsimp only [writer, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact platform (RegistrationNativePlatformOrdinaryWriter.write reserve frame) before held actual called

/-- The actual opening frame wrapper retains every prior frame and the primitive callback's Server floor. -/
theorem opening_floor (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (reached : result ∈ support (((opening input).run past).run before)) : ServerFloorH result.2.1.1 := by
  dsimp only [opening, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact opening_word input before held actual called

/-- The actual pending receive callback retains the floor with or without obtainable opening material. -/
theorem receive_open (pending : RawCtxInterpretedOpening.Opening
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × Frames) × State n source P KemSK)
    (reached : result ∈ support (((receiveOpen pending).run past).run before)) : ServerFloorH result.2.1.1 := by
  cases selected : recordArguments pending with
  | none =>
      simp only [receiveOpen, selected, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | some input =>
      simp only [receiveOpen, selected, StateT.run_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      exact opening_floor input past before held actual called

/-- One actual typed seal changes only primitive metadata, for every complete returned record or refusal. -/
theorem seal_word (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option CtxRomRecord × State n source P KemSK)
    (reached : result ∈ support ((recordSealWord decode material context plaintext).run before)) : ServerFloorH result.2.1.1 := by
  dsimp only [recordSealWord, worldWork, nativeWork, StateT.run] at reached
  simp only [Functor.map_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  dsimp only [recordSealWorld, StateT.run] at called
  simp only [bind_pure_comp, support_map] at called
  obtain ⟨reply, _, rfl⟩ := called
  cases reply with
  | none => exact held
  | some record => simpa only [afterRecordSeal, ServerFloorH, kernel] using held

/-- Converting the actual ordinary seal accounting leaves every Server peer counter unchanged. -/
theorem raw_seal (decode : RawDecoder) (material : Slot) (context : CtxRecordContext) (plaintext : Pqxdh.Bytes)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option CtxRomRecord × State n source P KemSK)
    (reached : result ∈ support ((rawSealWord decode material context plaintext).run before)) : ServerFloorH result.2.1.1 := by
  dsimp only [rawSealWord, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have current := seal_word decode material context plaintext before held actual called
  cases selected : actual.1 with
  | none => simpa only [selected] using current
  | some record => simpa only [selected, ordinarySealCharge, replaceRecord, ServerFloorH, kernel] using current

/-- The actual ordinary seal/writer callback supplies each reached floor internally in every context and optional-record branch. -/
theorem sealing_floor (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Option Pqxdh.Bytes × Frames) × State n source P KemSK)
    (reached : result ∈ support (((sealing decode reserve input).run past).run before)) : ServerFloorH result.2.1.1 := by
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

/-- The actual pending send wrapper retains its same reached Server floor for every optional ciphertext. -/
theorem send_seal (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Seal RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Option RawCtxSourceSend.Encrypted × Frames) × State n source P KemSK)
    (reached : result ∈ support (((sendSeal decode reserve pending).run past).run before)) : ServerFloorH result.2.1.1 := by
  simp only [sendSeal, StateT.run_map, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact sealing_floor decode reserve ⟨pending.material, pending.sequence, pending.context⟩ past before held actual called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.derive_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.derive_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.writer_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.writer_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.receive_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.receive_open

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.seal_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.seal_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.raw_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.raw_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.sealing_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.sealing_floor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.send_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.send_seal

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.mask excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.get_native_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.put_native_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform includes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.derive_floor includes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_word includes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.writer_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.receive_open includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.opening_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.seal_word includes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.raw_seal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.seal_word]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.sealing_floor includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.raw_seal, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.writer_floor]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.send_seal includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.sealing_floor]
