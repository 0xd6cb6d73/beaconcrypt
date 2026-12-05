-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalRosterFrontend
/-! The actual Beacon agreement driver preserves the physical World owner roster through original coins, provider/KEM effects and root-reference operations. Every full reached state and observation is retained; local Beacon ownership and physical roster readiness remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}

private theorem provider_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((providerWorkH work).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [providerWorkH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => physicalRosterH point.2) same).trans rfl

private theorem kem_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((kemProviderH setup selected pairs publicKey challenge exposed query).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_physical_roster cells _ before result supported
  · exact provider_physical_roster cells _ before result supported

private theorem hm_program_physical_roster {J : Type} {spec : OracleSpec J}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (handler : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before result, result ∈ support (simulateQ cells ((handler query).run before)) →
      physicalRosterH result.2 = physicalRosterH before)
    (work : OracleComp spec A) (before : StateH n source P KemSK)
    (result : A × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((simulateQ handler work).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1 actual.2 result continued).trans (frame query before actual called)

/-- Every literal saved-owner Beacon primitive preserves the entire physical roster under the same arbitrary interpreter, retaining its real provider, transcript, counters and all other reached effects. -/
theorem beacon_kernel_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((beaconKernelH setup selected pairs publicKey challenge exposed owner oneTime query).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  cases query with
  | inl request =>
    cases request with
    | inl primitive =>
      exact hm_program_physical_roster cells beaconCoinsH
        (fun coin state actual member => finished_effect_physical_roster cells (.inl coin) state actual trivial member)
        _ before result supported
    | inr kem => exact kem_physical_roster cells setup selected pairs publicKey challenge exposed (.inr kem) before result supported
  | inr secret =>
    simp only [beaconKernelH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
    cases supported
    rfl

/-- Every admitted, refused, literal or atom root leaf retains the entire physical roster while keeping its actual root map, cache and immutable observations. -/
theorem root_leaf_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (result : Option CellService.Handle × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((rootLeafH hmac index request word).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index request word before admitted,
      simulateQ_map] at supported
    obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact (congrArg (fun point => physicalRosterH point.2) same).trans rfl
  · rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused hmac index request word before admitted,
      simulateQ_pure] at supported
    have same := OracleComp.eq_of_mem_support_pure _ supported
    exact (congrArg (fun point => physicalRosterH point.2) same).trans rfl

/-- Actual root presence and Fixed-guarded per-call observations preserve the same whole physical roster from the complete reached result. -/
theorem root_program_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells ((rootProgramH hmac index query).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  simp only [rootProgramH, StateT.run, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, member, finished⟩ := supported
  rw [simulateQ_pure] at finished
  have same := OracleComp.eq_of_mem_support_pure _ finished
  exact (congrArg (fun point => physicalRosterH point.2.2) same).trans
    (root_leaf_physical_roster cells hmac index _ query.2 before.2 actual member)

private theorem beacon_old_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconOldH setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  simp only [beaconOldH, beaconBaseH, StateT.run_bind, StateT.run_map, StateT.run_lift,
    StateT.run_modify, map_pure, pure_bind, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
    Functor.map_map, simulateQ_map] at supported
  obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => physicalRosterH point.2.2) same).trans
    (hm_program_physical_roster cells _
      (beacon_kernel_physical_roster cells setup selected pairs publicKey challenge exposed owner oneTime)
      _ before.2 actual member)

/-- Every actual Beacon agreement query internally supplies its physical-roster frame, including original local journals, routed KEM changes and root observations. -/
theorem beacon_driver_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconDriverH setup selected pairs publicKey challenge exposed owner oneTime rootIndex query).run owners).run environment).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  cases query with
  | inl root =>
    change result ∈ support (simulateQ cells
      ((((beaconBaseH (rootProgramH setup.hmac rootIndex root)).run owners).run environment).run before)) at supported
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run, simulateQ_map] at supported
    obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact (congrArg (fun point => physicalRosterH point.2.2) same).trans
      (root_program_physical_roster cells setup.hmac rootIndex root before actual member)
  | inr old =>
    exact beacon_old_physical_roster cells setup selected pairs publicKey challenge exposed owner oneTime
      old owners environment before result supported

/-- Every unchanged adaptive Beacon driver retains the physical roster through the same full callback supports and reached states, under any same cell interpreter. -/
theorem beacon_driver_program_physical_roster
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((simulateQ (beaconDriverH setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work).run
        owners).run environment).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (beacon_driver_physical_roster cells setup selected pairs publicKey challenge exposed owner oneTime rootIndex
        query owners environment before actual called)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_kernel_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_kernel_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_program_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_program_physical_roster
