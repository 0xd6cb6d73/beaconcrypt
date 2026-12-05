-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceOwnerFinish

/-! Actual lower callbacks retain the existing private provider pool and its lifetime. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}

/-- An original auxiliary/classical computation retains the full private provider. -/
theorem auxiliary_provider_frame (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.auxiliary work).run before)) :
    result.2.1.2.1 = before.1.2.1 := by
  simp only [Component.ServerAccept.auxiliary, Component.finishNative, nativeWork,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  rfl

/-- Literal, refused and selected-atom root leaves retain the same full private provider. -/
theorem root_leaf_provider_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    result.2.1.2.1 = before.1.2.1 := by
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
      obtain ⟨reply, _, supported⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at supported
      subst result
      rfl
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl

/-- The actual root request/observation program preserves the same provider, with all receipts kept. -/
theorem root_program_provider_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((rootProgram hmac index query).run before)) :
    result.2.2.1.2.1 = before.2.1.2.1 := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, reached⟩, queried, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact root_leaf_provider_frame hmac index _ _ before.2 (reply, reached) queried

/-- Local all-state callback frames lift to the same full supported adaptive service run. -/
theorem service_provider_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (frames : ∀ query before result, result ∈ support ((implementation query).run before) → result.2.1.2.1 = before.1.2.1)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.1.2.1 = before.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact (ih reply middle result continued).trans (frames query before (reply, middle) queried)

/-- Real Beacon classical coin programs preserve the provider while executing every original draw. -/
theorem beacon_coins_provider_frame (work : ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ Component.BeaconFinish.beaconCoins work).run before)) :
    result.2.1.2.1 = before.1.2.1 := by
  apply service_provider_program _ _ work before result supported
  intro query entering returned returnedSupported
  exact congrArg Prod.fst (world_provider_frame (.inl query) entering returned returnedSupported)

/-- Each real saved-owner primitive retains the existing pool prefix; routed KEM is the only possible growth. -/
theorem beacon_kernel_keys_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before)) :
    ∃ extra, result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ extra := by
  rcases query with (query | query) | query
  · have frame := beacon_coins_provider_frame _ before result supported
    exact ⟨[], by simpa only [List.append_nil] using congrArg (fun current => current.1.keys) frame⟩
  · exact component_keys_prefix setup selected pairs publicKey challenge exposed (.inr query) before result supported
  · simp only [Component.BeaconFinish.beaconKernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨[], by simp⟩

/-- Local per-query pool prefixes lift through the complete same-run adaptive service state. -/
theorem service_keys_program {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (frames : ∀ query before result, result ∈ support ((implementation query).run before) →
      ∃ extra, result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ extra)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    ∃ extra, result.2.1.2.1.1.keys = before.1.2.1.1.keys ++ extra := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨[], by simp⟩
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    obtain ⟨firstExtra, firstPrefix⟩ := frames query before (reply, middle) queried
    obtain ⟨nextExtra, nextPrefix⟩ := ih reply middle result continued
    exact ⟨firstExtra ++ nextExtra, by rw [nextPrefix, firstPrefix, List.append_assoc]⟩

/-- Actual old agreement retains earlier keys while the same owner/kernel/query and journal advance. -/
theorem finish_old_keys_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query owners environment before)) :
    ∃ extra, result.2.2.1.2.1.1.keys = before.2.1.2.1.1.keys ++ extra := by
  change result ∈ support ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner oneTime query).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.beaconOld, Component.BeaconFinish.agreementJournal,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind] at supported
  change result ∈ support ((fun observed => (((observed.1, owners),
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), observed.2)) <$>
    ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2)) at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact service_keys_program _
    (beacon_kernel_keys_prefix setup selected pairs publicKey challenge exposed owner oneTime)
    _ before.2 actual actualSupported

/-- Root interception and old agreement preserve the pool lifetime in their actual separate branches. -/
theorem finish_driver_keys_prefix (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query owners environment before)) :
    ∃ extra, result.2.2.1.2.1.1.keys = before.2.1.2.1.1.keys ++ extra := by
  cases query with
  | inl query =>
    simp only [Component.BeaconFinish.beaconDriver, Component.BeaconFinish.beaconRoot,
      Component.BeaconFinish.beaconBase, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    have same := root_program_provider_frame setup.hmac rootIndex query before actual actualSupported
    exact ⟨[], by simpa only [List.append_nil] using congrArg (fun current => current.1.keys) same⟩
  | inr query => exact finish_old_keys_prefix setup selected pairs publicKey challenge exposed owner oneTime query owners environment before result supported

/-- Internal provider lifetime: old keys persist and an entered marker never resets. -/
def ProviderExtends (before after : RegistrationNativeSecretWordKemProvider.State KemSK) : Prop :=
  (∃ extra, after.1.keys = before.1.keys ++ extra) ∧
    ∀ marker, before.2 = some marker → after.2 = some marker

/-- A retained actual provider satisfies its lifetime relation reflexively. -/
theorem provider_extends_refl (before : RegistrationNativeSecretWordKemProvider.State KemSK) :
    ProviderExtends before before :=
  ⟨⟨[], by simp⟩, fun _ present => present⟩

/-- Append-only keys and the persistent original marker compose through the same reached middle state. -/
theorem provider_extends_trans (before middle after : RegistrationNativeSecretWordKemProvider.State KemSK)
    (first : ProviderExtends before middle) (second : ProviderExtends middle after) :
    ProviderExtends before after := by
  obtain ⟨firstExtra, firstKeys⟩ := first.1
  obtain ⟨nextExtra, nextKeys⟩ := second.1
  exact ⟨⟨firstExtra ++ nextExtra, by rw [nextKeys, firstKeys, List.append_assoc]⟩,
    fun marker present => second.2 marker (first.2 marker present)⟩

/-- Every actual routed KEM callback internally supplies its full same-result lifetime relation. -/
theorem component_provider_extends (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 :=
  ⟨component_keys_prefix setup selected pairs publicKey challenge exposed query before result supported,
    fun marker present => component_phase_persistent setup selected pairs publicKey challenge marker exposed query before present result supported⟩

/-- Local actual provider-lifetime steps lift through the complete supported adaptive service run. -/
theorem service_provider_lifetime {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      ProviderExtends before.1.2.1 result.2.1.2.1)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, queried, continued⟩ := supported
    exact provider_extends_trans _ _ _ (steps query before (reply, middle) queried) (ih reply middle result continued)

/-- The real Beacon primitive supplies the lifetime relation from its actual coin or routed-KEM branch. -/
theorem beacon_kernel_provider_lifetime (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support
      ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner oneTime query).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  rcases query with (query | query) | query
  · have frame := beacon_coins_provider_frame _ before result supported
    rw [frame]
    exact provider_extends_refl _
  · exact component_provider_extends setup selected pairs publicKey challenge exposed (.inr query) before result supported
  · simp only [Component.BeaconFinish.beaconKernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact provider_extends_refl _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.auxiliary_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.auxiliary_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_provider_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_keys_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_keys_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_keys_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_keys_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_keys_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_keys_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ProviderExtends' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.ProviderExtends
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_lifetime
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_provider_lifetime

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_provider_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_keys_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_keys_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_keys_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_keys_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_keys_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_keys_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_old_keys_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_keys_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_phase_persistent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_provider_frame]
