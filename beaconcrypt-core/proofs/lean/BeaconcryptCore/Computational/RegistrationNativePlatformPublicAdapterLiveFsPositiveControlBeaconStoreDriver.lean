-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconStoreFrontend
/-! Actual saved-owner Beacon agreement and installation preserve the complete optional opaque Server store at the same reached states, retaining real provider/journal/root/owner effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}

private theorem finished_coin_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp) (coin : unifSpec.Domain)
    (before : StateH n source P KemSK) (result : unifSpec.Range coin × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((beaconCoinsH coin).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported
  exact finish_native_server_store _ before result
    (fun actual member => world_server_store _ before actual
      (fun reached called => effects_server_store (.inl coin) True.intro before.1.1.server.world.world reached called) member)
    raw

private theorem provider_store_interpreted
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((providerWorkH work).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  simp only [providerWorkH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, _member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => serverStoreH point.2) same).trans rfl

private theorem kem_store_interpreted
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((kemProviderH setup selected pairs publicKey challenge exposed query).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_store_interpreted cells _ before result supported
  · exact provider_store_interpreted cells _ before result supported

private theorem hm_program_store_interpreted {J : Type} {spec : OracleSpec J}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (handler : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before result, result ∈ support (simulateQ cells ((handler query).run before)) →
      serverStoreH result.2 = serverStoreH before)
    (work : OracleComp spec A) (before : StateH n source P KemSK)
    (result : A × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((simulateQ handler work).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1 actual.2 result continued).trans (frame query before actual called)

/-- Every literal saved-owner Beacon primitive preserves the entire optional Server store under the same arbitrary interpreter, retaining its real provider, transcript, counters and all other reached effects. -/
theorem beacon_kernel_server_store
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
    serverStoreH result.2 = serverStoreH before := by
  cases query with
  | inl request =>
    cases request with
    | inl primitive =>
      exact hm_program_store_interpreted cells beaconCoinsH
        (fun coin state actual member => finished_coin_server_store cells coin state actual member)
        _ before result supported
    | inr kem => exact kem_store_interpreted cells setup selected pairs publicKey challenge exposed (.inr kem) before result supported
  | inr secret =>
    simp only [beaconKernelH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
    cases supported
    rfl

private theorem beacon_old_server_store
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
    serverStoreH result.2.2 = serverStoreH before.2 := by
  simp only [beaconOldH, beaconBaseH, StateT.run_bind, StateT.run_map, StateT.run_lift,
    StateT.run_modify, map_pure, pure_bind, bind_pure_comp,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
    Functor.map_map, simulateQ_map] at supported
  obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => serverStoreH point.2.2) same).trans
    (hm_program_store_interpreted cells _
      (beacon_kernel_server_store cells setup selected pairs publicKey challenge exposed owner oneTime)
      _ before.2 actual member)

/-- Every actual Beacon agreement query internally supplies its Server-store frame, including original local journals, routed KEM changes and root observations. -/
theorem beacon_driver_server_store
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
    serverStoreH result.2.2 = serverStoreH before.2 := by
  cases query with
  | inl root =>
    change result ∈ support (simulateQ cells
      ((((beaconBaseH (rootProgramH setup.hmac rootIndex root)).run owners).run environment).run before)) at supported
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.beacon_base_run, simulateQ_map] at supported
    obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact (congrArg (fun point => serverStoreH point.2.2) same).trans
      (root_program_server_store setup.hmac rootIndex root before actual
        (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ member))
  | inr old =>
    exact beacon_old_server_store cells setup selected pairs publicKey challenge exposed owner oneTime
      old owners environment before result supported

/-- Every unchanged adaptive Beacon driver retains the optional Server store through the same full callback supports and reached states, under any same cell interpreter. -/
theorem beacon_driver_program_server_store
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
      (beacon_driver_server_store cells setup selected pairs publicKey challenge exposed owner oneTime rootIndex
        query owners environment before actual called)

/-- Every original observed non-install World effect retains the whole store with its real precharge and reached observations. -/
theorem observed_noninstall_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (quiet : (fun request : (PqxdhRecordLiftInterface.EnvEffects n).Domain => match request with
      | .inl _ => True
      | .inr capability => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet capability) query)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((liftObservedH (finishNativeH (worldWorkH (effectsH query)))).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  exact observed_lift_server_store _ before result
    (fun actual member => finish_native_server_store _ before.2 actual
      (fun body entered => world_server_store _ before.2 body
        (fun reached called => effects_server_store query quiet before.2.1.1.server.world.world reached called) entered)
      member) (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported)

/-- The typed Beacon installer changes only its physical owner slot, retaining the entire optional Server store on both ready/refused outcomes. -/
theorem beacon_install_kernel_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (before : StateH n source P KemSK) (result : Bool × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((beaconInstallKernelH owner shell kernel).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  have kept : (installBeaconKernelH owner shell kernel before.1.1.server.world.world).2.server =
      before.1.1.server.world.world.server := by
    dsimp only [installBeaconKernelH]
    split <;> rfl
  exact finish_native_server_store _ before result
    (fun actual member => world_server_store _ before actual
      (fun reached called =>
        (congrArg (fun point => point.2.server) (OracleComp.eq_of_mem_support_pure _ called)).trans kept) member)
    (PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported)

/-- Lifting that SAME typed installer through both local Beacon layers retains its whole reached Server store. -/
theorem beacon_install_base_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : KernelH)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconBaseH (liftObservedH (beaconInstallKernelH owner shell kernel))).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  simp only [beacon_base_run, lift_observed_run, Functor.map_map, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => serverStoreH point.2.2) same).trans
    (beacon_install_kernel_server_store cells owner shell kernel before.2 actual called)

/-- The original local phase publication retains the whole persistent Server store with the actual current-owner update. -/
theorem beacon_phase_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Unit × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconPhaseH index phase).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  apply frontend_server_store cells _ _ _ owners environment before result supported
  intro current env
  exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_kernel_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_kernel_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_program_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_driver_program_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_noninstall_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_noninstall_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_kernel_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_kernel_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_base_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_install_base_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_phase_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_phase_server_store
