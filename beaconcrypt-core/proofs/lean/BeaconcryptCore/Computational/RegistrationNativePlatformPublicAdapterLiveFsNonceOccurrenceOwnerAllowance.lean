-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrencePhysicalFrames

/-! The literal owner send pays its selected seal charge from its same returned kernel and retains the actual physical tables before publication. Empty sends, failed ciphertext replies and all reached Frames/Word/counter coordinates remain original. These internal laws introduce no final caller origin or allowance premise. -/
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
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E Metadata : Type}

private theorem allowance_interpreted_support {ι κ B : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (implementation : QueryImpl spec (OracleComp target)) (work : OracleComp spec B) (result : B)
    (supported : result ∈ support (simulateQ implementation work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn generalizing result with
  | pure value => simpa only [simulateQ_pure, support_pure, Set.mem_singleton_iff] using supported
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at supported
    obtain ⟨reply, _, supported⟩ := supported
    exact (mem_support_bind_iff _ _ _).mpr ⟨reply, mem_support_query _ _, ih reply _ supported⟩

/-- Forward interpretation retains the ENTIRE original service result and drops only the separate allocation counter. -/
theorem compiled_service_forward_support
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp ServiceSpec A) (counter : Nat) (result : A × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal) work)).run counter)) :
    result.1 ∈ support work :=
  allowance_interpreted_support (evaluateCells kdf world stop direction ordinal) work result.1
    (compiled_forward_support _ counter result supported)

/-- Actual compiled send retains the physical tables at its same full reached state. -/
theorem compiled_send_physical_frame (decode : RawDecoder)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.send decode reserve entry context).run past).run before))).run counter)) :
    physicalTables result.1.2 = physicalTables before :=
  physical_record_send_frame decode reserve entry context past before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- Actual compiled receive retains the physical tables and every other full reached coordinate. -/
theorem compiled_receive_physical_frame
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (entry : Kernel) (sequence : Std.U64) (context : RawCtxWholeOwner.OpenContext)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((Kernel × core.option.Option RawCtxWholeOwner.Decrypted) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.receive entry sequence context).run past).run before))).run counter)) :
    physicalTables result.1.2 = physicalTables before :=
  physical_record_receive_frame entry sequence context past before result.1
    (compiled_service_forward_support kdf world stop direction ordinal _ counter result supported)

/-- The literal empty-send guard and actual stored owner determine the charged send allowance. -/
noncomputable def ownerSendCharge (direction : Direction) (ordinal : Nat) (sender : Std.U64)
    (plaintext : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata) : Nat :=
  if plaintext.isEmpty then 0 else sendCharge direction ordinal
    (RawCtxChainSend.normalBegin storage.kernel
      ⟨plaintext, storage.expectedSender, sender, storage.associatedData⟩)

private theorem active_owner_send_run
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) (active : plaintext.isEmpty = false) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext storage).run past).run before))).run counter =
    (fun actual => ((((actual.1.1.1.2, {storage with kernel := actual.1.1.1.1}), actual.1.1.2), actual.1.2), actual.2)) <$>
      (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
        (((Component.Records.send RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder reserve storage.kernel
          ⟨plaintext, storage.expectedSender, sender, storage.associatedData⟩).run past).run before))).run counter := by
  simp only [RawCtxChainOwner.sendOwner, active, Bool.false_eq_true, ite_false,
    Component.Records.ownerCalls, bind_pure_comp, simulateQ_map,
    StateT.run_map]

/-- The complete compiled owner send has its literal charge, without a callback or admission certificate. -/
theorem compiled_owner_send_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext).run storage).run past).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (ownerSendCharge direction ordinal sender plaintext storage) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext storage).run past).run before))).run counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) _
  cases empty : plaintext.isEmpty with
  | true =>
    simp only [RawCtxChainOwner.sendOwner, empty, ite_true, StateT.run_pure, simulateQ_pure, ownerSendCharge]
    exact isQueryBoundP_pure _ _ _
  | false =>
    rw [active_owner_send_run kdf world stop direction ordinal reserve sender plaintext storage past before counter empty,
      isQueryBoundP_map_iff]
    simp only [ownerSendCharge, empty, Bool.false_eq_true, ite_false]
    exact compiled_record_send_bound RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      kdf world stop direction ordinal reserve storage.kernel _ past before counter

/-- The same supported owner result pays charge and returned sender potential and retains the exact current physical tables. -/
theorem compiled_owner_send_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (sender : Std.U64) (plaintext : Pqxdh.Bytes) (storage : Component.Records.RecordOwner Metadata)
    (past : Frames) (before : State n source P KemSK) (counter : Nat)
    (result : (((Option RawCtxSourceSend.Encrypted × Component.Records.RecordOwner Metadata) × Frames) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext).run storage).run past).run before))).run counter)) :
    ownerSendCharge direction ordinal sender plaintext storage +
      sendPotential direction ordinal result.1.1.1.2.kernel.send_chain ≤ sendPotential direction ordinal storage.kernel.send_chain ∧
      physicalTables result.1.2 = physicalTables before := by
  change result ∈ support ((simulateQ Known.compiler
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((RawCtxChainOwner.sendOwner (Component.Records.ownerCalls reserve) sender plaintext storage).run past).run before))).run counter) at supported
  cases empty : plaintext.isEmpty with
  | true =>
    simp only [RawCtxChainOwner.sendOwner, empty, ite_true, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at supported
    subst result
    simp only [ownerSendCharge, empty, ite_true, Nat.zero_add]
    exact ⟨Nat.le_refl _, True.intro⟩
  | false =>
    rw [active_owner_send_run kdf world stop direction ordinal reserve sender plaintext storage past before counter empty] at supported
    simp only [support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    have paid := compiled_record_send_amortized RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      kdf world stop direction ordinal reserve storage.kernel
      ⟨plaintext, storage.expectedSender, sender, storage.associatedData⟩ past before counter actual reached
    have frame := compiled_send_physical_frame RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
      kdf world stop direction ordinal reserve storage.kernel
      ⟨plaintext, storage.expectedSender, sender, storage.associatedData⟩ past before counter actual reached
    simp only [ownerSendCharge, empty, Bool.false_eq_true, ite_false]
    exact ⟨paid, frame⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerSendCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerSendCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_paid

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_forward_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_send_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_send_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_receive_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_record_receive_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ownerSendCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_owner_send_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_send_amortized]
