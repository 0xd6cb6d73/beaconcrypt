-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerAllowance

/-! Whole physical Server record steps pay their exact selected charge from actual stored peers and publish returned storage over the same reached state. Missing-server outcomes, optional replies, raw attempts, all frames and lower effects remain original. Startup/root-birth/lifetime and final generic nonce exclusion remain separate internal obligations. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- Actual physical Server presence and query determine the whole-step charge. -/
noncomputable def serverStepCharge (direction : Direction) (ordinal : Nat)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) : Nat :=
  match before.1.1.server.world.world.server with
  | none => 0
  | some server => serverQueryCharge direction ordinal query server

/-- The complete actual compiled Server step internally supplies its stored-peer charge, including missing-server replies. -/
theorem compiled_server_step_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.serverRecordStep reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (serverStepCharge direction ordinal query before) := by
  change ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (Component.Records.serverRecordStep reserve route decode query before))).run counter).IsQueryBoundP _ _
  cases found : before.1.1.server.world.world.server with
  | none =>
    cases query <;>
      simp only [Component.Records.serverRecordStep, found, simulateQ_pure, StateT.run_pure, serverStepCharge]
    all_goals exact isQueryBoundP_pure _ _ _
  | some server =>
    simp only [Component.Records.serverRecordStep, found, simulateQ_map, StateT.run_map,
      isQueryBoundP_map_iff, serverStepCharge]
    exact compiled_server_query_bound kdf world stop direction ordinal reserve route decode query server [] before counter

/-- Actual current-state Server publication pays charge plus the whole reached physical allowance from its entering allowance. -/
theorem compiled_server_step_paid
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) (counter : Nat)
    (result : (RawCtxServerMixed.SourceSpec.Range query × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler
      (simulateQ (evaluateCells kdf world stop direction ordinal)
        ((Component.Records.serverRecordStep reserve route decode query).run before))).run counter)) :
    serverStepCharge direction ordinal query before + recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  change result ∈ support ((simulateQ Known.compiler
    (simulateQ (evaluateCells kdf world stop direction ordinal)
      (Component.Records.serverRecordStep reserve route decode query before))).run counter) at supported
  cases found : before.1.1.server.world.world.server with
  | none =>
    cases query <;>
      simp only [Component.Records.serverRecordStep, found, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at supported
    all_goals subst result
    all_goals simpa only [serverStepCharge, found, Nat.zero_add] using Nat.le_refl (recordAllowance direction ordinal before.1.1.server.world.world)
  | some server =>
    simp only [Component.Records.serverRecordStep, found, simulateQ_map, StateT.run_map, support_map] at supported
    obtain ⟨actual, reached, rfl⟩ := supported
    have paid := compiled_server_query_paid kdf world stop direction ordinal reserve route decode query server [] before counter actual reached
    have sameOwners := congrArg Prod.snd paid.2
    change actual.1.2.1.1.server.world.world.owners = before.1.1.server.world.world.owners at sameOwners
    have published : recordAllowance direction ordinal
        (Component.Records.publishServerRecord server.sender actual.1.1.1.2
          (PqxdhDeploymentNative.serverTag query) actual.1.1.2 actual.1.2).1.1.server.world.world =
        serverAllowance direction ordinal (some ⟨server.sender, actual.1.1.1.2⟩) +
          (before.1.1.server.world.world.owners.map (phaseAllowance direction ordinal)).sum := by
      simp only [recordAllowance, Component.Records.publishServerRecord, Component.Records.produceRecord,
        replaceRecord, sameOwners]
    simp only [serverStepCharge, found]
    rw [published]
    have localPaid := paid.1
    simp only [recordAllowance, found]
    omega

/-- The original entering physical Server is part of the complete physical allowance. -/
theorem server_step_charge_le (direction : Direction) (ordinal : Nat)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) :
    serverStepCharge direction ordinal query before ≤ recordAllowance direction ordinal before.1.1.server.world.world := by
  cases found : before.1.1.server.world.world.server with
  | none =>
    simp only [serverStepCharge, found]
    exact Nat.zero_le _
  | some server =>
    simp only [serverStepCharge, found, recordAllowance]
    exact (server_query_charge_le direction ordinal query server).trans (Nat.le_add_right _ _)

/-- Whole actual compiled Server work inherits the entering physical allowance without any caller frame or budget. -/
theorem compiled_server_step_potential_bound
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.Records.serverRecordStep reserve route decode query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordAllowance direction ordinal before.1.1.server.world.world) :=
  (compiled_server_step_bound kdf world stop direction ordinal reserve route decode query before counter).mono
    (server_step_charge_le direction ordinal query before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverStepCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverStepCharge

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_paid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_paid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_charge_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_potential_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverStepCharge includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.serverQueryCharge]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_bound]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_paid includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_query_paid]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_step_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_query_charge_le]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_potential_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_server_step_bound]
