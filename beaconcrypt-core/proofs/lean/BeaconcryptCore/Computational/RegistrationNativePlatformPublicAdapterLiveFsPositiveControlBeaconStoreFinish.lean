-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconStorePost
/-! The complete original Finish computation preserves the whole optional Server store across every preparation, driver, opening, installation and fresh-state commit outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Every original authentication choice retains the complete optional Server store, including actual abort effects and the pure stored-phase write-back. -/
theorem prepare_choice_server_store
    (cells : QueryImpl CellSpec ProbComp) (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((prepareChoiceH index owner oneTime reply).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  cases reply with
  | fail error | div =>
    simp only [prepareChoiceH, StateT.run_map, simulateQ_map] at supported
    obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact (congrArg (fun point => serverStoreH point.2.2) same).trans
      (beacon_rejected_server_store cells owner _ owners environment before actual called)
  | ok answer => cases answer with
    | Err failure => cases failure with
      | Rejected _ =>
        simp only [prepareChoiceH, StateT.run_map, beacon_restored_run, map_pure, simulateQ_pure,
          mem_support_pure_iff] at supported
        cases supported
        rfl
      | Aborted _ =>
        simp only [prepareChoiceH, StateT.run_map, simulateQ_map] at supported
        obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
        exact (congrArg (fun point => serverStoreH point.2.2) same).trans
          (beacon_rejected_server_store cells owner _ owners environment before actual called)
    | Ok authenticated =>
      simp only [prepareChoiceH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
      cases supported
      rfl

/-- Actual active preparation retains the whole Server store for every packet and authentication result at the same reached state. -/
theorem prepare_active_server_store
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((prepareActiveH setup index owner oneTime pending aborted packet).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  simp only [prepareActiveH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, rest⟩ := supported
  exact (prepare_choice_server_store cells index owner oneTime actual.1.1.1
    actual.1.1.2 actual.1.2 actual.2 result rest).trans
      (beacon_prepare_prefix_server_store cells setup index pending aborted packet owners environment before actual called)

/-- Missing owners, every local phase and every original aborted-state branch preserve the entire Server store without an incoming phase or presence premise. -/
theorem prepare_finish_server_store
    (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((prepareFinishH setup index packet).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  simp only [prepareFinishH, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | some saved =>
    simp only [found] at supported
    cases phase : saved.phase with
    | fresh | freshWithCoins scalar | established completed | aborted control =>
      simp only [phase, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
      cases supported
      rfl
    | initSent pending scalar =>
      simp only [phase] at supported
      cases terminal : pending.aborted_state with
      | fail failure | div =>
        simp only [terminal, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
        cases supported
        rfl
      | ok aborted =>
        simp only [terminal] at supported
        exact prepare_active_server_store cells setup index saved scalar pending aborted packet
          owners environment before result supported

section CompleteFinish
variable (cells : QueryImpl CellSpec ProbComp) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable (exposed : Bool) (wire : RegistrationNativeWire.Wire) (rootIndex index : Nat)
variable (packet : Option registration.ResponsePacket)

/-- Every literal Finish-interface branch internally preserves the whole optional Server store at its actual full supported result. -/
theorem finish_handler_server_store
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((finishHandlerH setup selected pairs publicKey challenge exposed wire rootIndex index packet query).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  rcases query with requested | ⟨owner, oneTime, query⟩
  · cases requested
    exact prepare_finish_server_store cells setup index packet owners environment before result supported
  · cases query with
    | inl query =>
      exact beacon_driver_server_store cells setup selected pairs publicKey challenge exposed owner oneTime rootIndex query
        owners environment before result supported
    | inr ready => exact beacon_post_server_store cells setup wire index owner ready owners environment before result supported

/-- Every adaptive original Finish program retains the full store through the same full callback states, without a caller frame certificate. -/
theorem finish_program_server_store {Value : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)) Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((simulateQ (finishHandlerH setup selected pairs publicKey challenge exposed wire rootIndex index packet) work).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (finish_handler_server_store cells setup selected pairs publicKey challenge exposed wire rootIndex index packet
        query owners environment before actual called)

/-- Complete observed Finish keeps the optional Server store through the actual initial mask and fresh reached-state local commit. -/
theorem finish_observed_server_store
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((finishObservedH setup selected pairs publicKey challenge exposed wire rootIndex index packet).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  rw [finishObservedH, RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_observed_work_run,
    simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  have frame := finish_program_server_store cells setup selected pairs publicKey challenge exposed wire rootIndex index packet
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
    (maskNativeH before.2.1.1).beacons (envPartH (maskNativeH before.2.1.1).server.world)
    (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) actual called
  exact (congrArg (fun point => serverStoreH point.2.2) same).trans
    ((rejoin_beacon_server_store actual.1.1.2 actual.1.2 actual.2.2).trans
      (frame.trans (server_store_mask before.2)))

/-- The actual complete H Finish preserves the whole optional Server store for all replies and all root observations under any same interpreter. -/
theorem finish_h_server_store
    (before : StateH n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((finishH setup selected pairs publicKey challenge exposed wire rootIndex index packet).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  simp only [finishH, runObservedH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => serverStoreH point.2) same).trans
    (finish_observed_server_store cells setup selected pairs publicKey challenge exposed wire rootIndex index packet
      ([], before) actual called)

end CompleteFinish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_choice_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_choice_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_active_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_active_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_finish_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_finish_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_handler_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_handler_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_program_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_program_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_observed_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_observed_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.finish_h_server_store
