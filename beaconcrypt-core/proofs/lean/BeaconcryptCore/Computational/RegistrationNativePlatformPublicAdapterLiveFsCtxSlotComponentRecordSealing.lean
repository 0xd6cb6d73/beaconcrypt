-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSealSource

/-! The all-input ordinary Slot sealing callback preserves public AD refusal, the literal unfiltered component call and the actual reached writer/frame/platform state. Its supported Prefix is derived internally from the SAME seal and writer executions; no caller width, nonce, reply or body certificate is required. Original native source comparison remains a separate composition boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The typed context contains only the actual public AD, prepared sequence and encoded sender; material and plaintext are absent from this context constructor. -/
def rawSealContext (sequence : Std.U64) (context : RawCtxSourceSend.SealContext)
    (admitted : context.associatedData.length = 151) : CtxRecordContext :=
  ⟨⟨context.associatedData, sequence.val, context.senderId.val⟩,
    admitted, sequence.bv.isLt, context.senderId.bv.isLt⟩

/-- This proof-only source view recovers the exact original material key/nonce and public context by Slot constructors, preserving known aliases without any key inequality or caller context equality. -/
theorem raw_seal_input_source (key : CtxKey)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (admitted : input.context.associatedData.length = 151) :
    let native : RawCtxSourceSend.SealInput :=
      ⟨RawCtxSelectedMessageKey.interpret key input.material, input.sequence, input.context⟩
    RawCtxCanonicalSeal.sourceKey native = materialKey input.material key ∧
      RawCtxCanonicalSeal.sourceInput native admitted = materialSealInput input.material
        (rawSealContext input.sequence input.context admitted) input.context.plaintext := by
  rcases input with ⟨material, sequence, context⟩
  cases material with
  | known value => exact ⟨rfl, rfl⟩
  | hidden nonce => exact RawCtxSelectedMessageSealing.selected_input key nonce sequence context admitted

/-- Every raw Slot input either retains the entered AEAD refusal charge or issues ONE literal unfiltered typed seal and the actual writer at its reached state, without a hidden-key evaluator or nonce test. -/
noncomputable def sealing (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (ServiceM n source P KemSK) (Option Pqxdh.Bytes) := fun past before =>
  if admitted : input.context.associatedData.length = 151 then do
    let head ← (rawSealWord decode input.material
      (rawSealContext input.sequence input.context admitted) input.context.plaintext).run before
    match head.1 with
    | none => pure ((none, past), head.2)
    | some record => ((writer reserve ⟨input.sequence, input.context.senderId, record.encode⟩).run past).run head.2
  else pure ((none, past), chargeNative .sealing before)

private theorem sealing_bind_apply {A B S : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

private theorem sealing_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) :
    (pure value : StateT S m A) before = pure (value, before) := rfl

/-- Exact interpretation keeps the SAME complete seal head result and invokes the actual writer with its reached Word/CTX; refusal preserves its one entered native charge and original frames. -/
theorem sealing_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        (((sealing decode reserve input).run past).run before))).run ctx =
      if admitted : input.context.associatedData.length = 151 then do
        let head ← (simulateQ (Component.source decode ctxCrypto key)
          (simulateQ (evaluateCells crypto world stop direction ordinal)
            ((rawSealWord decode input.material (rawSealContext input.sequence input.context admitted)
              input.context.plaintext).run before))).run ctx
        match head.1.1 with
        | none => pure (((none, past), head.1.2), head.2)
        | some record =>
            (simulateQ (Component.source decode ctxCrypto key)
              (simulateQ (evaluateCells crypto world stop direction ordinal)
                (((writer reserve ⟨input.sequence, input.context.senderId, record.encode⟩).run past).run head.1.2))).run head.2
      else pure (((none, past), chargeNative .sealing before), ctx) := by
  classical
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [sealing, StateT.run, dite_eq_left admitted, simulateQ_bind, sealing_bind_apply]
    apply bind_congr
    intro head
    cases reply : head.1.1 with
    | none => simp only [simulateQ_pure, sealing_pure_apply]
    | some record => rfl
  · simp only [sealing, StateT.run, dite_eq_right admitted, simulateQ_pure, sealing_pure_apply]

/-- Every actual all-input sealing execution preserves the complete combined Prefix internally, including wrong-width refusal and every returned writer/P/frame outcome. -/
theorem sealing_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (((Option Pqxdh.Bytes × RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        (((sealing decode reserve input).run past).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  classical
  rw [sealing_run] at supported
  by_cases admitted : input.context.associatedData.length = 151
  · simp only [dite_eq_left admitted, mem_support_bind_iff] at supported
    obtain ⟨head, headSupport, tailSupport⟩ := supported
    have headHeld := raw_seal_word_prefix decode ctxCrypto key crypto world stop direction ordinal
      input.material (rawSealContext input.sequence input.context admitted) input.context.plaintext before ctx
      held head headSupport
    cases reply : head.1.1 with
    | none =>
        simp only [reply, support_pure, Set.mem_singleton_iff] at tailSupport
        cases tailSupport
        exact headHeld
    | some record =>
        simp only [reply] at tailSupport
        exact writer_prefix decode ctxCrypto key crypto world stop direction ordinal reserve
          ⟨input.sequence, input.context.senderId, record.encode⟩ past head.1.2 head.2 headHeld result tailSupport
  · simp only [dite_eq_right admitted, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact charge_native_prefix .sealing key ctx before held

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealContext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealContext
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_input_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_input_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_prefix
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealContext excludes [
  BeaconcryptCore.Computational.RawCtxSourceSend.SealContext.plaintext,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_input_source includes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageSealing.selected_input]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.rawSealWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.chargeNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.CtxRomAuth.ctxSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.sealing_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.raw_seal_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.writer_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.charge_native_prefix]
