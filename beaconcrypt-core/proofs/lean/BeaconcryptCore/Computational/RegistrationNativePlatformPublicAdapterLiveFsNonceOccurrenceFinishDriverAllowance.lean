-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishPostAllowance

/-! Actual saved-owner Beacon agreement preserves both physical record tables through its real classical coins, early provider, root memo and full local/observed driver. These frames join physical post payment to the same reached agreement state; they assert no unchanged provider, root memo or whole Word. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem finish_driver_service_frame {J : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (frames : ∀ query before result, result ∈ support ((implementation query).run before) →
      physicalTables result.2 = physicalTables before)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    physicalTables result.2 = physicalTables before := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact (ih reply reached result continued).trans (frames query before (reply, reached) queried)

private theorem finish_coin_physical_frame (query : unifSpec.Domain) (before : State n source P KemSK)
    (result : unifSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.beaconCoins query).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.BeaconFinish.beaconCoins, Component.World.maskedQueries,
    Component.finishNative, StateT.run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  change actual ∈ support ((worldWork (effects (.inl query))).run before) at entered
  have frame := physical_world_frame (effects (.inl query)) before (fun raw queried => by
    simp only [effects, StateT.run, sampled, bind_pure_comp, support_map] at queried
    obtain ⟨draw, _, rfl⟩ := queried
    rfl) actual entered
  exact frame

private theorem finish_provider_physical_frame
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.provider work).run before)) :
    physicalTables result.2 = physicalTables before := by
  obtain ⟨original, _, rfl⟩ := component_provider_supported work before result supported
  rfl

/-- Actual routed KEM operations retain both physical tables and their complete optional provider result. -/
theorem finish_routed_physical_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    physicalTables result.2 = physicalTables before := by
  rcases query with query | (query | query)
  · exact finish_provider_physical_frame _ before result supported
  · exact finish_provider_physical_frame _ before result supported
  · cases exposed <;> exact finish_provider_physical_frame _ before result supported

/-- Every saved-owner primitive supplies its actual physical frame internally, including charged coins and absence. -/
theorem finish_kernel_physical_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner source)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner scalar query).run before)) :
    physicalTables result.2 = physicalTables before := by
  rcases query with (query | query) | query
  · exact finish_driver_service_frame _ finish_coin_physical_frame _ before result supported
  · exact finish_routed_physical_frame setup selected pairs publicKey challenge exposed (.inr query) before result supported
  · simp only [Component.BeaconFinish.beaconKernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl

/-- A root leaf may change roots, history and memo, while preserving both physical record tables on every actual reply. -/
theorem finish_root_leaf_physical_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (rootIndex : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac rootIndex request word).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [rootLeaf, StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [ite_eq_left admitted] at supported
    cases word with
    | literal value =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
    | atom =>
      rw [mem_support_bind_iff] at supported
      obtain ⟨actual, _, final⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at final
      subst result
      cases actual.1 <;> rfl
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl

/-- Actual Beacon root interception retains its local layers, observations and reached root effects around the same physical frame. -/
theorem finish_root_physical_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Bool × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconRoot hmac rootIndex query owners environment before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  simp only [Component.BeaconFinish.beaconRoot, Component.BeaconFinish.beaconBase, StateT.run,
    support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at entered
  obtain ⟨leaf, queried, final⟩ := entered
  simp only [support_pure, Set.mem_singleton_iff] at final
  subst actual
  exact finish_root_leaf_physical_frame hmac rootIndex _ query.2 before.2 leaf queried

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The actual public request journal and saved-owner ordinary agreement retain the SAME physical tables. -/
theorem finish_old_physical_frame (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner scalar query owners environment before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  change result ∈ support ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner scalar query).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.beaconOld, Component.BeaconFinish.agreementJournal,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind] at supported
  change result ∈ support ((fun observed => (((observed.1, owners),
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), observed.2)) <$>
    ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner scalar)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2)) at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact finish_driver_service_frame _
    (finish_kernel_physical_frame setup selected pairs publicKey challenge exposed owner scalar)
    _ before.2 actual entered

/-- Both actual driver branches preserve the physical tables while retaining their distinct complete reached state. -/
theorem finish_driver_physical_frame (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex query owners environment before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  cases query with
  | inl query => exact finish_root_physical_frame setup.hmac rootIndex query owners environment before result supported
  | inr query => exact finish_old_physical_frame setup selected pairs publicKey challenge exposed owner scalar query owners environment before result supported

/-- Arbitrary adaptive work over the actual driver shares that SAME physical frame, without a caller callback certificate. -/
theorem finish_driver_program_physical_frame (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex) work).run owners).run environment).run before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (finish_driver_physical_frame setup selected pairs publicKey challenge exposed owner scalar rootIndex query
        owners environment before actual queried)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_routed_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_routed_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_kernel_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_kernel_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_leaf_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_leaf_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_program_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_program_physical_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_routed_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_kernel_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_leaf_physical_frame excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_leaf_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_kernel_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_root_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_program_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_physical_frame]
