-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceTokenReport
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-! The actual saved-owner Beacon driver preserves the exact ordered handle observations and permanent source receipts through its original nested local owner and journal states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

theorem beacon_old_observed
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((beaconOldH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime query).run
        owners).run environment).run before)) : result.2.1 = before.1 := by
  simp only [beaconOldH, StateT.run_bind, StateT.run_lift, StateT.run_modify,
    bind_pure_comp, pure_bind, map_pure, beacon_base_run, lift_observed_run,
    StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨actual, _first, rfl⟩ := supported
  rfl

local notation "BeaconState" => (RegistrationNativeBeaconFrontend.State source × EnvH) × (List (Option Handle) × StateH n source P KemSK)

theorem beacon_query_progress
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) (before : BeaconState)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query × BeaconState)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime query).run before)) :
    ReceiptProgress index before.2 result.2.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  cases query with
  | inl selectedRoot =>
      simp only [beaconDriverH, beacon_base_run, support_map] at first
      obtain ⟨reached, next, rfl⟩ := first
      exact program_progress cfg.setup.hmac index selectedRoot before.2 reached next
  | inr old =>
      exact receiptProgress_frame index before.2 actual.2
        (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_old_frame cfg exposed owner oneTime old
          before.1.1 before.1.2 before.2 actual first)
        (beacon_old_observed cfg exposed owner oneTime old before.1.1 before.1.2 before.2 actual first)

theorem beacon_query_sessions
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) (before : BeaconState)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query × BeaconState)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime query).run before)) :
    result.2.2.2.1.1.server.sessions = before.2.2.1.1.server.sessions := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_run] at supported
  simp only [support_map] at supported
  obtain ⟨actual, first, rfl⟩ := supported
  cases query with
  | inl selectedRoot =>
      simp only [beaconDriverH, beacon_base_run, support_map] at first
      obtain ⟨reached, next, rfl⟩ := first
      simp only [rootProgramH, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at next
      obtain ⟨leaf, leafSupport, rfl⟩ := next
      exact leaf_sessions cfg.setup.hmac index _ selectedRoot.2 before.2.2 leaf leafSupport
  | inr old =>
      exact (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_old_frame cfg exposed owner oneTime old
        before.1.1 before.1.2 before.2 actual first).sessions

theorem beacon_program_fields {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (before : BeaconState) (result : Value × BeaconState)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime) work).run before)) :
    ReceiptProgress index before.2 result.2.2 ∧
      result.2.2.2.1.1.server.sessions = before.2.2.1.1.server.sessions := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ ⟨receiptProgress_refl index before.2, rfl⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      have suffix := ih actual.1 actual.2 result rest
      exact ⟨receiptProgress_trans index before.2 actual.2.2 result.2.2
        (beacon_query_progress cfg index exposed owner oneTime query before actual first) suffix.1,
        suffix.2.trans (beacon_query_sessions cfg index exposed owner oneTime query before actual first)⟩

/-- Flattening only reassociates local states, so the actual nested driver execution has the same derived facts. -/
theorem beacon_body_fields {Value : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support
      ((((simulateQ (beaconDriverH cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed owner oneTime index) work).run
        owners).run environment).run before)) :
    ReceiptProgress index before result.2 ∧ result.2.2.1.1.server.sessions = before.2.1.1.server.sessions := by
  have actual : (result.1.1.1, ((result.1.1.2, result.1.2), result.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beaconDriverFlatH cfg index exposed owner oneTime) work).run
        ((owners, environment), before)) := by
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.beacon_flat_h_program_run, support_map]
    exact ⟨result, supported, rfl⟩
  exact beacon_program_fields cfg index exposed owner oneTime work ((owners, environment), before) _ actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_old_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_old_observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_query_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_query_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_query_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_query_sessions

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_program_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_program_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_body_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.beacon_body_fields
