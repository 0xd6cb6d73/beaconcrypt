-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishPool

/-! Actual whole Finish retains the provider lifetime and internally transports existing owner handles. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open PqxdhJointKdfGame PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem pure_lifetime (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact provider_extends_refl _

private theorem rejected_lifetime {B : Type} (owner : Owner source) (reply : B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((B × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.rejectedBase owner reply owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  simp only [Component.BeaconFinish.rejectedBase, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  have same := congrArg Prod.fst (world_provider_frame _ before.2 actual actualSupported)
  rw [same]
  exact provider_extends_refl _

private theorem choice_lifetime {index : Nat} (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareChoice index owner scalar reply owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases reply with
  | fail error =>
    change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.fail error)).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    exact rejected_lifetime owner _ owners environment before actual queried
  | div =>
    change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar .div).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    exact rejected_lifetime owner _ owners environment before actual queried
  | ok reply =>
    cases reply with
    | Err failure =>
      cases failure with
      | Rejected rejected =>
        change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.ok (.Err (.Rejected rejected)))).run owners).run environment).run before) at supported
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, queried, rfl⟩ := supported
        rw [Component.BeaconFinish.restored_base_run, support_pure, Set.mem_singleton_iff] at queried
        subst actual
        exact provider_extends_refl _
      | Aborted abortedFailure =>
        change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.ok (.Err (.Aborted abortedFailure)))).run owners).run environment).run before) at supported
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, queried, rfl⟩ := supported
        exact rejected_lifetime owner _ owners environment before actual queried
    | Ok authenticated => exact pure_lifetime _ owners environment before result supported

private theorem authentication_prefix_lifetime (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareAuthentication setup index pending aborted packet owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  have phaseRun :
      (Component.BeaconFinish.phaseBase (n := n) (source := source) (P := P) (KemSK := KemSK)
        index (.aborted aborted)).run owners =
      pure ((), match owners[index]? with
        | none => owners
        | some owner => owners.set index {owner with phase := .aborted aborted}) := rfl
  change result ∈ support ((((Component.BeaconFinish.prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareAuthentication, StateT.run_bind, phaseRun, pure_bind] at supported
  exact authentication_provider_lifetime setup _ _ _ _ _ supported

private theorem active_lifetime (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  change result ∈ support ((((Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨reply, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
  exact provider_extends_trans _ _ _
    (authentication_prefix_lifetime setup index pending aborted packet owners environment before _ queried)
    (choice_lifetime owner scalar reply nextOwners nextEnvironment nextBefore result continued)

/-- Every actual preparation branch retains the full provider lifetime, including pre-transition failures. -/
theorem finish_prepare_provider_lifetime (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepare setup index packet owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  change result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact pure_lifetime _ owners environment before result supported
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      exact pure_lifetime _ owners environment before result supported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact pure_lifetime _ owners environment before result supported
    | established completed =>
      simp only [found, phase] at supported
      exact pure_lifetime _ owners environment before result supported
    | aborted control =>
      simp only [found, phase] at supported
      exact pure_lifetime _ owners environment before result supported
    | initSent pending scalar =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact pure_lifetime _ owners environment before result supported
      | div =>
        simp only [found, phase, aborted] at supported
        exact pure_lifetime _ owners environment before result supported
      | ok control =>
        simp only [found, phase, aborted] at supported
        exact active_lifetime setup index owner scalar pending control packet owners environment before result supported

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem old_lifetime (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner scalar query owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  change result ∈ support ((((Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner scalar query).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.beaconOld, Component.BeaconFinish.agreementJournal,
    StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind] at supported
  change result ∈ support ((fun observed => (((observed.1, owners),
      {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), observed.2)) <$>
    ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (simulateQ (Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner scalar)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (some owner.kemHandle) query)).run before.2)) at supported
  simp only [Functor.map_map, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact service_provider_lifetime _
    (beacon_kernel_provider_lifetime setup selected pairs publicKey challenge exposed owner scalar)
    _ before.2 actual actualSupported

/-- Actual root and saved-owner agreement branches preserve the same provider lifetime. -/
theorem finish_driver_provider_lifetime (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex query owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  cases query with
  | inl query =>
    simp only [Component.BeaconFinish.beaconDriver, Component.BeaconFinish.beaconRoot,
      Component.BeaconFinish.beaconBase, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    rw [root_program_provider_frame setup.hmac rootIndex query before actual actualSupported]
    exact provider_extends_refl _
  | inr query => exact old_lifetime setup selected pairs publicKey challenge exposed owner scalar query owners environment before result supported


/-- Every actual full Finish callback supplies its provider lifetime internally. -/
theorem finish_handler_provider_lifetime (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  rcases query with unitQuery | ⟨savedOwner, scalar, query⟩
  · cases unitQuery
    exact finish_prepare_provider_lifetime setup index packet owners environment before result supported
  · cases query with
    | inl query => exact finish_driver_provider_lifetime setup selected pairs publicKey challenge exposed savedOwner scalar rootIndex query owners environment before result supported
    | inr ready => exact finish_post_provider_lifetime setup.source index savedOwner ready owners environment before result supported

/-- The full original adaptive Finish client preserves the provider lifetime on its actual reached state. -/
theorem finish_body_provider_lifetime (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 :=
  beacon_provider_program _ (finish_handler_provider_lifetime setup selected pairs publicKey challenge exposed rootIndex index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client owners environment before result supported

/-- Actual observed Finish commits owners into the current reached native state without resetting the provider. -/
theorem finish_observed_provider_lifetime (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  rw [Component.BeaconFinish.observed_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_body_provider_lifetime setup selected pairs publicKey challenge exposed rootIndex index packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) original originalSupported

/-- The actual public Finish retains every old key and any entered challenge marker on all returned outcomes. -/
theorem finish_provider_lifetime (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    ProviderExtends before.1.2.1 result.2.1.2.1 := by
  rw [Component.BeaconFinish.finish_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_observed_provider_lifetime setup selected pairs publicKey challenge exposed rootIndex index packet ([], before) original originalSupported

/-- Actual handle-map retention and the same reached pool prefix transport the internal owner-range invariant. -/
theorem finish_owner_handles (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK)
    (held : OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    OwnerHandles result.2.1.1.beacons result.2.1.2.1.1.keys.length := by
  obtain ⟨extra, keys⟩ := (finish_provider_lifetime setup selected pairs publicKey challenge exposed rootIndex index packet before result supported).1
  have grows : before.1.2.1.1.keys.length ≤ result.2.1.2.1.1.keys.length := by
    rw [keys, List.length_append]
    exact Nat.le_add_right _ _
  have transported := owner_handles_mono before.1.1.beacons _ _ held grows
  simpa only [OwnerHandles, finish_owner_handles_map setup selected pairs publicKey challenge exposed rootIndex index packet before result supported] using transported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_provider_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_provider_lifetime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.authentication_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_provider_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_provider_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_provider_lifetime includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_provider_lifetime]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_provider_lifetime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_owner_handles_map,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.owner_handles_mono]
