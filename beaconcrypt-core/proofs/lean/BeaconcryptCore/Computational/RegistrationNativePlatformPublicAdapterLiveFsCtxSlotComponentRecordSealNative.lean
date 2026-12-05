-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentRecordSeal

/-! The original raw sealing callback runs detached AEAD before width refusal and then the SAME shared hash and actual writer at their reached states. These full native Word/frame normal forms retain every allocation/refusal effect and do not assert a compiled Slot callback or whole-controller law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

private noncomputable def sealCalls
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl RawCtxSourceSeal.SealSpec
      (StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
          (n := n) (source := source) (P := P) (KemSK := KemSK)))
  | .inl input => nativeBackend setup codec reserve (.inr (.inl input))
  | .inr (.inl bytes) => nativeBackend setup codec reserve (.inr (.inr (.inr (.inl bytes))))
  | .inr (.inr frame) => nativeBackend setup codec reserve (.inr (.inr (.inr (.inr frame))))

/-- The exact original raw source callback uses the literal logged native AEAD, hash and writer branches, retaining complete changing native Word and frame states. -/
noncomputable def nativeSealing
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceSend.SealInput) :
    StateT RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
        (n := n) (source := source) (P := P) (KemSK := KemSK)) (Option Pqxdh.Bytes) :=
  simulateQ (sealCalls setup codec reserve) (RawCtxSourceSeal.sealInput input)

private def afterNativeSeal
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with native := (Function.update record.primitive.1.native .sealing
      (record.primitive.1.native .sealing + 1))}, record.primitive.2)} before

private theorem native_seal_head
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceSeal.AeadInput)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((sealCalls setup codec reserve (.inl input)).run past).run before =
      pure ((some (setup.source.crypto.aeadSeal input.key input.nonce input.associatedData input.plaintext), past),
        afterNativeSeal before) :=
  native_backend_sealing setup codec reserve input past before

/-- This is exactly the original mixed-backend raw-seal AST, with no extra query, source evaluation or caller body certificate. -/
theorem native_sealing_program
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceSend.SealInput) :
    nativeSealing (n := n) (source := source) setup codec reserve input =
      simulateQ (nativeBackend setup codec reserve)
        (simulateQ RawCtxMixedOwner.sendLift
          (simulateQ RawCtxSourceSeal.sealLift (RawCtxSourceSeal.sealInput input))) := by
  rw [nativeSealing, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  rcases query with aead | (bytes | frame) <;>
    simp only [sealCalls, QueryImpl.compose, RawCtxSourceSeal.sealLift,
      RawCtxMixedOwner.sendLift, simulateQ_spec_query]

/-- Exact full-run transport identifies this raw callback with the original logged primitive/P/frame computation, retaining every other native Word coordinate without an invariant or caller source certificate. -/
theorem native_sealing_full_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (input : RawCtxSourceSend.SealInput)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeSealing setup codec reserve input).run past).run before =
      (fun result => ((result.1.1, result.2.2),
        (({(replaceSourceRecord {before.1.1.server.world.world with primitive := result.1.2} before).1.1
          with platform := result.2.1}, before.1.2), before.2))) <$>
        (((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeBackendH setup codec reserve)
          (simulateQ RawCtxMixedOwner.sendLift
            (simulateQ RawCtxSourceSeal.sealLift (RawCtxSourceSeal.sealInput input)))).run
              before.1.1.server.world.world.primitive).run (before.1.1.platform, past)) := by
  rw [native_sealing_program]
  exact native_backend_program_run setup codec reserve _ past before

/-- Wrong AD width refuses only AFTER the real detached AEAD, retaining its one native.sealing charge and complete reached Word/P/frames; no hash or writer occurs. -/
theorem native_sealing_invalid
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (invalid : input.context.associatedData.length ≠ 151)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    ((nativeSealing setup codec reserve input).run past).run before =
      pure ((none, past), afterNativeSeal before) := by
  simp only [nativeSealing, RawCtxSourceSeal.sealInput, simulateQ_bind,
    simulateQ_spec_query, StateT.run_bind, native_seal_head, pure_bind]
  simp only [invalid, ite_false, simulateQ_pure, StateT.run_pure]

private def afterNativeSealHash (bytes : Pqxdh.Bytes) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let record := before.1.1.server.world.world
  replaceSourceRecord {record with primitive :=
    ({record.primitive.1 with
      uniform := record.primitive.1.uniform + Known.hashBill bytes record.primitive.2
      native := (Function.update
        (Function.update record.primitive.1.native RawCtxMixedOwner.CallKind.sealing
          (record.primitive.1.native .sealing + 1))
        RawCtxMixedOwner.CallKind.hash (record.primitive.1.native .hash + 1))}, cache)} before

/-- Admitted raw sealing retains AEAD then ONE shared hash and invokes the original full-state writer at THAT reached hash state, including all refused reservations and frame attempts. -/
theorem native_sealing_admitted
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (input : RawCtxSourceSend.SealInput) (admitted : input.context.associatedData.length = 151)
    (past : RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.Frames)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) :
    let sealed := setup.source.crypto.aeadSeal
      (RawCtxSourceSeal.aeadInput input).key (RawCtxSourceSeal.aeadInput input).nonce
      (RawCtxSourceSeal.aeadInput input).associatedData (RawCtxSourceSeal.aeadInput input).plaintext
    let bytes := RawCtxSourceSeal.hashInput input sealed.2
    simulateQ (CellService.impl crypto world stop + CellService.coins)
      (((nativeSealing setup codec reserve input).run past).run before) = (do
      let raw ← (ctxRandomOracle ((), bytes)).run before.1.1.server.world.world.primitive.2
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        (((nativeWriter setup codec reserve (RawCtxSourceSeal.frame input sealed.1 sealed.2 raw.1.toList)).run past).run
          (afterNativeSealHash bytes raw.2 before))) := by
  dsimp only
  simp only [nativeSealing, RawCtxSourceSeal.sealInput, simulateQ_bind,
    simulateQ_spec_query, StateT.run_bind, native_seal_head, pure_bind]
  simp only [admitted, setup.source.crypto.aeadSeal_tag_length, ite_true]
  simp only [simulateQ_spec_query, sealCalls, native_backend_hash, StateT.run_bind, simulateQ_bind]
  rw [native_hash_backend]
  simp only [bind_map_left, simulateQ_spec_query]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSealing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_full_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_full_run
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_invalid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_invalid
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_admitted
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSealing includes [
  BeaconcryptCore.Computational.RawCtxSourceSeal.sealInput,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeBackend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.nativeSealing excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.CtxRomAuth.ctxSeal]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_program includes [
  QueryImpl.simulateQ_compose]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_full_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_program_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_invalid includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_sealing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_sealing_admitted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_hash_backend,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records.native_backend_sealing]
