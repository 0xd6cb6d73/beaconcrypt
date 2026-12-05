-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPublicRoutingFacts
/-! Actual ordinary commands retain the original inner transcript as a prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [AdapterSealPrimitive.Operations]

/-- Every SAME supported ordinary command retains the entire prior inner transcript, regardless of its optional reply or actual effects. -/
theorem ordinary_h_inner_prefix (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (command : RegistrationNativePlatformPublicAdapterInterface.Command)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).Range (.inr command) ×
      (StateG CellService.Handle source KemSK × StateH n source P KemSK))
    (supported : actual ∈ support (simulateQ cells
      ((ordinaryClientH cfg index target serverKid bounds refused (.inr command)).run (client, before)))) :
    ∃ later, actual.2.1.ledger.ledger.transcript = client.ledger.ledger.transcript ++ later := by
  change actual ∈ support (simulateQ cells
    ((stack (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG last cfg.setup.source.crypto serverKid bounds refused)
      (wordH cfg index target) (.inl (.inl (.inr command)))).run (client, before))) at supported
  rw [client_ordinary_h_run] at supported
  have mapped := simulateQ_map cells
    ((lowH cfg index (maskNativeH before.1.1).parsedAccepts (.inl (.inr command))).run
      ((maskNativeH before.1.1, before.1.2), before.2))
    (fun low : (RegistrationNativePlatformPublicAdapterInterface.Spec.Range (.inr command) ×
        List (Option CellService.Handle)) × StateH n source P KemSK =>
      (RegistrationNativeInterface.project .P
          (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr command))) low.1.1,
        (ordinaryAfterH command low.1.1 low.1.2 before client, low.2)))
  have transported := (congrArg (fun work => actual ∈ support work) mapped).mp supported
  obtain ⟨low, _member, rfl⟩ := OracleComp.mem_support_map_peel _ _ transported
  exact ⟨_, ordinary_after_inner_transcript command low.1.1 low.1.2 before client⟩

/-- The original server loop retains its SAME incoming inner transcript through all optional send replies. -/
theorem server_loop_h_inner_prefix (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (kid : U64) (plaintext : Slice U8) (count : Nat)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : Option RawCtxSourceSend.Encrypted ×
      (StateG CellService.Handle source KemSK × StateH n source P KemSK))
    (supported : actual ∈ support (simulateQ cells
      ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
        (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop kid plaintext count)).run (client, before)))) :
    ∃ later, actual.2.1.ledger.ledger.transcript = client.ledger.ledger.transcript ++ later := by
  induction count generalizing client before actual with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst actual
    exact ⟨[], by simp⟩
  | succ count ih =>
    change actual ∈ support (simulateQ cells
      ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
        (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicServerLoop kid plaintext count >>= fun _ =>
          ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query
            (.inr (.serverSend kid plaintext)) : OracleComp
              (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
                (Option RawCtxSourceSend.Encrypted)))).run (client, before))) at supported
    rw [simulateQ_bind, StateT.run_bind] at supported
    simp only [simulateQ_spec_query, simulateQ_bind] at supported
    obtain ⟨middle, prefixMember, finalMember⟩ := (mem_support_bind_iff _ _ _).mp supported
    obtain ⟨firstTail, firstEq⟩ := ih client before middle prefixMember
    obtain ⟨lastTail, lastEq⟩ := ordinary_h_inner_prefix cfg cells index target serverKid bounds refused
      (.serverSend kid plaintext) middle.2.1 middle.2.2 actual finalMember
    exact ⟨firstTail ++ lastTail, by rw [lastEq, firstEq, List.append_assoc]⟩

/-- The original beacon loop retains its SAME incoming inner transcript through all optional send replies. -/
theorem beacon_loop_h_inner_prefix (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (owner : Nat) (plaintext : Slice U8) (count : Nat)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : Option RawCtxSourceSend.Encrypted ×
      (StateG CellService.Handle source KemSK × StateH n source P KemSK))
    (supported : actual ∈ support (simulateQ cells
      ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
        (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop owner plaintext count)).run (client, before)))) :
    ∃ later, actual.2.1.ledger.ledger.transcript = client.ledger.ledger.transcript ++ later := by
  induction count generalizing client before actual with
  | zero =>
    simp only [RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst actual
    exact ⟨[], by simp⟩
  | succ count ih =>
    change actual ∈ support (simulateQ cells
      ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
        (RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration.publicBeaconLoop owner plaintext count >>= fun _ =>
          ((RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P).query
            (.inr (.beaconSend owner plaintext)) : OracleComp
              (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.Ordinary .P)
                (Option RawCtxSourceSend.Encrypted)))).run (client, before))) at supported
    rw [simulateQ_bind, StateT.run_bind] at supported
    simp only [simulateQ_spec_query, simulateQ_bind] at supported
    obtain ⟨middle, prefixMember, finalMember⟩ := (mem_support_bind_iff _ _ _).mp supported
    obtain ⟨firstTail, firstEq⟩ := ih client before middle prefixMember
    obtain ⟨lastTail, lastEq⟩ := ordinary_h_inner_prefix cfg cells index target serverKid bounds refused
      (.beaconSend owner plaintext) middle.2.1 middle.2.2 actual finalMember
    exact ⟨firstTail ++ lastTail, by rw [lastEq, firstEq, List.append_assoc]⟩

/-- The exact original warmup preserves the actual registration transcript prefix for either sender role and every position. -/
theorem warmup_h_inner_prefix (cfg : Runtime n source P KemSK E base)
    (cells : QueryImpl CellSpec ProbComp) (index : Nat)
    {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : U64)
    (client : StateG CellService.Handle source KemSK) (before : StateH n source P KemSK)
    (actual : Option RawCtxSourceSend.Encrypted ×
      (StateG CellService.Handle source KemSK × StateH n source P KemSK))
    (supported : actual ∈ support (simulateQ cells
      ((simulateQ (ordinaryClientH cfg index target serverKid bounds refused)
        (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.warmup direction position)).run (client, before)))) :
    ∃ later, actual.2.1.ledger.ledger.transcript = client.ledger.ledger.transcript ++ later := by
  cases direction with
  | beaconToServer => exact beacon_loop_h_inner_prefix cfg cells index target serverKid bounds refused _ _ _ client before actual supported
  | serverToBeacon => exact server_loop_h_inner_prefix cfg cells index target serverKid bounds refused _ _ _ client before actual supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_h_inner_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ordinary_h_inner_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_loop_h_inner_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_loop_h_inner_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_loop_h_inner_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_loop_h_inner_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.warmup_h_inner_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.warmup_h_inner_prefix
