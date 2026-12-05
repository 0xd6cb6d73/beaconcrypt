-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSendCallbackCount

/-! The actual compiled send pays its selected-query charge from the SAME entering and returned sender-chain allowance. Forward support retains the complete original Frames/Word result; receive frames and physical storage composition remain separate from any final client statement. No caller budget or source inverse is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Actual admission internally bounds its entered charge by its original sender allowance. -/
theorem normal_send_charge_le_potential (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (context : RawCtxSourceSend.SealContext) :
    sendCharge direction ordinal (RawCtxChainSend.normalBegin entry context) ≤
      sendPotential direction ordinal entry.send_chain := by
  cases chosen : RawCtxChainSend.normalBegin entry context with
  | exhausted original saved => simp [sendCharge]
  | requested pending =>
    have origin := normal_send_requested_origin entry context pending chosen
    simp only [sendCharge, origin.2.2]
    rcases entry.send_chain with ⟨lineage, handle⟩
    cases handle with
    | known chain => simp [sendPotential]
    | lineage index =>
      simp only [sendPotential]
      split_ifs <;> simp_all

/-- Whole actual compiled send inherits its original sender allowance with no callback or admission hypothesis. -/
theorem compiled_record_send_potential_bound
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Component.Records.send decode reserve entry context).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (sendPotential direction ordinal entry.send_chain) :=
  (compiled_record_send_bound decode kdf world stop direction ordinal reserve entry context past before counter).mono
    (normal_send_charge_le_potential direction ordinal entry context)

private theorem kernel_interpreted_support {ι κ A : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (implementation : QueryImpl spec (OracleComp target)) (work : OracleComp spec A) (result : A)
    (supported : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn generalizing result with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, supported⟩ := supported
    exact (mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query _ _, ih reply _ supported⟩

/-- The SAME actual compiled send result pays its syntactic charge from the actual committed sender chain. -/
theorem compiled_record_send_amortized
    (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.send decode reserve entry context).run past).run before))).run counter)) :
    sendCharge direction ordinal (RawCtxChainSend.normalBegin entry context) +
      sendPotential direction ordinal result.1.1.1.1.send_chain ≤
      sendPotential direction ordinal entry.send_chain := by
  have actual := compiled_forward_support _ counter result supported
  have original := kernel_interpreted_support (evaluateCells kdf world stop direction ordinal)
    (((Component.Records.send decode reserve entry context).run past).run before) _ actual
  exact record_send_amortized direction ordinal decode reserve entry context past before result.1 original

/-- The actual compiled receive preserves its entering sender while retaining its ENTIRE reached Frames/Word/counter. -/
theorem compiled_record_receive_sender
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.receive entry sequence context).run past).run before))).run counter)) :
    result.1.1.1.1.send_chain = entry.send_chain := by
  have actual := compiled_forward_support _ counter result supported
  have original := kernel_interpreted_support (evaluateCells kdf world stop direction ordinal)
    (((Component.Records.receive entry sequence context).run past).run before) _ actual
  have transported : (result.1.1.1, (result.1.1.2, result.1.2)) ∈ support
      ((simulateQ Component.Records.receiveLabels.flattenStateT
        (RawCtxChainReceive.execute entry sequence context)).run (past, before)) := by
    rw [simulateQ_flattenStateT_run, bind_pure_comp, support_map]
    exact ⟨result.1, original, rfl⟩
  exact receive_execute_sender Component.Records.receiveLabels.flattenStateT entry sequence context
    (past, before) _ transported

/-- The SAME actual receive result cannot replenish the selected sender allowance. -/
theorem compiled_record_receive_potential
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.receive entry sequence context).run past).run before))).run counter)) :
    sendPotential direction ordinal result.1.1.1.1.send_chain = sendPotential direction ordinal entry.send_chain :=
  congrArg (sendPotential direction ordinal)
    (compiled_record_receive_sender kdf world stop direction ordinal entry sequence context past before counter result supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_charge_le_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_charge_le_potential

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_potential_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_amortized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_amortized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_sender

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_potential

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_charge_le_potential includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_potential_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_charge_le_potential]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_amortized includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_amortized, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_sender includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.receive_execute_sender, simulateQ_flattenStateT_run, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_potential includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_receive_sender]
