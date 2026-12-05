-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkBundle

/-! Actual Server agreement work retains the request journal, root observations and complete reached Word. The literal bounded driver supplies its source allowance internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Value : Type}
variable {base : OracleSpec I}

/-- The observed lift retains the same full-state allowance and ordered observations. -/
theorem lift_observed_cost
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (cap : Nat) (bounded : ∀ state, (work.run state).IsTotalQueryBound cap)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((liftObservedH work).run before).IsTotalQueryBound cap := by
  simpa only [liftObservedH, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using bounded before.2

/-- The real pre-call request journal changes state without an oracle query. -/
theorem server_request_cost (request : RegistrationAgreementExecutor.Request)
    (before : StateH n source P KemSK) :
    ((serverRequestH request).run before).IsTotalQueryBound 0 := by
  simp only [serverRequestH, getNativeH, putNativeH, StateT.run]
  trivial

private theorem agreement_step_queries
    (frame : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame).IsTotalQueryBound 1 := by
  cases phase : frame.skeleton <;>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, phase,
      RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals first
    | trivial
    | split <;> first
      | trivial
      | apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
        · simp [IsTotalQueryBound, isQueryBound_query_iff]
        · intro reply
          first | trivial | cases reply <;> trivial

private theorem reference_drive_queries (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame).IsTotalQueryBound fuel := by
  induction fuel generalizing frame with
  | zero => trivial
  | succ fuel ih =>
    have ordinary : (do
        let result ← simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift
          (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)
        match result with
        | .ok next => RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel next
        | .fail error => pure (.fail error)
        | .div => pure .div).IsTotalQueryBound (fuel + 1) := by
      rw [Nat.add_comm fuel 1]
      apply isTotalQueryBound_bind (n₁ := 1) (n₂ := fuel)
      · exact (agreement_step_queries frame).simulateQ_of_step (fun query => by
          simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.oldLift,
            IsTotalQueryBound, isQueryBound_query_iff])
      · intro result
        cases result with
        | ok next => exact ih next
        | fail error => trivial
        | div => trivial
    cases phase : frame.skeleton
    case RootKdf pending =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program, simulateQ_map,
        simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.rootLift,
        IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]
      omega
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive, phase]
      convert ordinary using 1
      rfl

private theorem reference_entry_queries (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated).IsTotalQueryBound 9 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
  cases initial : agreement.begin_server_agreement control status authenticated with
  | fail error => trivial
  | div => trivial
  | ok phase => exact reference_drive_queries 9 _

/-- Nine actual bounded agreement iterations use the public primitive allowance. -/
def serverCost (qKeygen qEncap : Nat) : Nat := 9 * trustedCost qKeygen qEncap

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (qKeygen qEncap : Nat)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
include keygenBound encapBound functional

/-- Every literal ordinary Server kernel callback is bounded at every complete Word state. -/
theorem server_kernel_cost (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed query).run before).IsTotalQueryBound (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  rcases query with (other | kem) | root
  · exact (primitive_other_cost cfg.setup cfg.checks cfg.representation cfg.created.seed other before).mono
      (by unfold trustedCost; omega)
  · exact (provider_query_cost configuration target ready prepared exposed (.inr kem) before
      qKeygen qEncap keygenBound encapBound functional).mono (by unfold trustedCost; omega)
  · trivial

/-- Actual ordinary routing preserves all key checks and commits its request before the primitive. -/
theorem server_old_cost (exposed : Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed query).run before).IsTotalQueryBound (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  have quoted : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server (KemSK := KemSK) cfg.checks query).IsTotalQueryBound 1 := by
    rcases query with ⟨request, word⟩
    cases request with
    | convertPublic key | convertSecret role | generate role | dh request | root request =>
      exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
    | decapsulate ciphertext => trivial
    | encapsulate key =>
      cases key with
      | none => trivial
      | some key =>
        by_cases allowed : cfg.checks.kemKey (RegistrationRootInput.pqKey key) = true
        · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, allowed, ↓reduceIte,
            RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate]
          apply (isQueryBound_map_iff _ _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2
          exact (isQueryBound_query_iff _ 1 (fun _ b => 0 < b) (fun _ b => b - 1)).2 (by decide)
        · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server, allowed]
          trivial
  unfold serverOldH
  simpa only [Nat.zero_add, Nat.one_mul] using hm_bind_cost _ _ 0 (1 * trustedCost qKeygen qEncap)
    (fun state => server_request_cost query.1 state)
    (fun _ state => state_program_cost _ _ 1 (trustedCost qKeygen qEncap) quoted
      (fun request current => server_kernel_cost configuration target ready prepared qKeygen qEncap
        keygenBound encapBound functional exposed request current) state) before

/-- Root interception and ordinary routing retain the actual ordered observation list. -/
theorem server_driver_cost (exposed : Bool) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed index query).run before).IsTotalQueryBound (trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  cases query with
  | inl query =>
    simp only [serverDriverH, StateT.run_bind]
    rw [← Nat.zero_add (trustedCost qKeygen qEncap)]
    apply isTotalQueryBound_bind (n₁ := 0) (n₂ := trustedCost qKeygen qEncap)
      (lift_observed_cost _ 0 (fun state => server_request_cost _ state) before)
    intro result
    exact (root_program_cost cfg.setup.hmac index query result.2).mono (by unfold trustedCost; omega)
  | inr query =>
    exact lift_observed_cost _ _
      (fun state => server_old_cost configuration target ready prepared qKeygen qEncap
        keygenBound encapBound functional exposed query state) before

/-- The actual complete Server agreement has no caller admission, state or whole-method budget premise. -/
theorem server_agreement_cost (exposed : Bool) (index : Nat) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run before).IsTotalQueryBound
        (serverCost qKeygen qEncap) := by
  exact state_program_cost _ _ 9 (trustedCost qKeygen qEncap)
    (reference_entry_queries control status authenticated)
    (fun query state => server_driver_cost configuration target ready prepared qKeygen qEncap
      keygenBound encapBound functional exposed index query state) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lift_observed_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lift_observed_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_request_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_request_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.serverCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.serverCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_kernel_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_kernel_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_old_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_old_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_driver_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_driver_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_agreement_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_agreement_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_kernel_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.primitive_other_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.provider_query_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_old_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.hm_bind_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_kernel_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_driver_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.root_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_old_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lift_observed_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_agreement_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.state_program_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_driver_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.lift_observed_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_request_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
