-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionFinish

/-! Literal preparation, saved-owner ordinary/root agreement and complete observed/public/typed Finish preserve the internal session/provider condition. The actual memo index, phase gates, early failures, observations and complete reached state remain unchanged as execution data. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open PqxdhJointKdfGame PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

/-- Local actual callback preservation composes through the entire adaptive service run. -/
theorem service_atom_session_invariant {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (steps : ∀ query before, AtomSessionInvariant before → ∀ result,
      result ∈ support ((implementation query).run before) → AtomSessionInvariant result.2)
    (work : OracleComp spec A) (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    AtomSessionInvariant result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact ih reply reached (steps query before held (reply, reached) queried) result continued

/-- Actual classical draws retain sessions and the phase lifetime without restricting any draw. -/
theorem beacon_coins_atom_session_invariant (work : ProbComp A)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ Component.BeaconFinish.beaconCoins work).run before)) :
    AtomSessionInvariant result.2 := by
  apply service_atom_session_invariant _ _ work before held result supported
  intro query entering invariant returned returnedSupported
  exact world_query_atom_session_invariant (.inl query) entering invariant returned returnedSupported

private theorem pure_session_step (value : A) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : Env) (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact held

private theorem prepare_rejected_session {B : Type} (owner : Owner source) (reply : B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((B × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.rejectedBase owner reply owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  simp only [Component.BeaconFinish.rejectedBase, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact world_query_atom_session_invariant _ before.2 held actual actualSupported

private theorem choice_session {index : Nat} (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareChoice index owner scalar reply owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  cases reply with
  | fail error =>
    change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.fail error)).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    exact prepare_rejected_session owner _ owners environment before held actual queried
  | div =>
    change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar .div).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    exact prepare_rejected_session owner _ owners environment before held actual queried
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
        exact held
      | Aborted abortedFailure =>
        change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.ok (.Err (.Aborted abortedFailure)))).run owners).run environment).run before) at supported
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, queried, rfl⟩ := supported
        exact prepare_rejected_session owner _ owners environment before held actual queried
    | Ok authenticated => exact pure_session_step _ owners environment before held result supported

private theorem authentication_prefix_session (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareAuthentication setup index pending aborted packet owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  have phaseRun :
      (Component.BeaconFinish.phaseBase (n := n) (source := source) (P := P) (KemSK := KemSK)
        index (.aborted aborted)).run owners =
      pure ((), match owners[index]? with
        | none => owners
        | some owner => owners.set index {owner with phase := .aborted aborted}) := rfl
  change result ∈ support ((((Component.BeaconFinish.prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareAuthentication, StateT.run_bind, phaseRun, pure_bind] at supported
  exact beacon_authentication_atom_session_invariant setup _ _ _ _ held _ supported

private theorem active_session (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((((Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨⟨reply, nextOwners⟩, nextEnvironment⟩, nextBefore⟩, queried, continued⟩ := supported
  exact choice_session owner scalar reply nextOwners nextEnvironment nextBefore
    (authentication_prefix_session setup index pending aborted packet owners environment before held _ queried) result continued

/-- Every actual preparation branch retains the full session invariant, including pre-transition failures. -/
theorem finish_prepare_atom_session_invariant (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepare setup index packet owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  change result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact pure_session_step _ owners environment before held result supported
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      exact pure_session_step _ owners environment before held result supported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact pure_session_step _ owners environment before held result supported
    | established completed =>
      simp only [found, phase] at supported
      exact pure_session_step _ owners environment before held result supported
    | aborted control =>
      simp only [found, phase] at supported
      exact pure_session_step _ owners environment before held result supported
    | initSent pending scalar =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact pure_session_step _ owners environment before held result supported
      | div =>
        simp only [found, phase, aborted] at supported
        exact pure_session_step _ owners environment before held result supported
      | ok control =>
        simp only [found, phase, aborted] at supported
        exact active_session setup index owner scalar pending control packet owners environment before held result supported

/-- Every actual Beacon primitive supplies session preservation from its own coin/routed/refusal branch. -/
theorem beacon_kernel_atom_session_invariant (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool) (owner : Owner source)
    (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed owner scalar query).run before)) :
    AtomSessionInvariant result.2 := by
  rcases query with (query | query) | query
  · exact beacon_coins_atom_session_invariant _ before held result supported
  · exact routed_atom_session_invariant setup selected pairs publicKey challenge exposed (.inr query) before held result supported
  · simp only [Component.BeaconFinish.beaconKernel, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem old_session (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconOld setup selected pairs publicKey challenge exposed owner scalar query owners environment before)) :
    AtomSessionInvariant result.2.2 := by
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
  exact service_atom_session_invariant _
    (beacon_kernel_atom_session_invariant setup selected pairs publicKey challenge exposed owner scalar)
    _ before.2 held actual actualSupported

/-- Actual root and saved-owner agreement branches preserve the same session invariant. -/
theorem finish_driver_atom_session_invariant (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query) ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex query owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  cases query with
  | inl query =>
    simp only [Component.BeaconFinish.beaconDriver, Component.BeaconFinish.beaconRoot,
      Component.BeaconFinish.beaconBase, support_map] at supported
    obtain ⟨actual, actualSupported, rfl⟩ := supported
    have framed := root_program_session_provider_frame setup.hmac rootIndex query before actual actualSupported
    exact atom_session_frame before.2 actual.2.2 held framed.1 framed.2
  | inr query => exact old_session setup selected pairs publicKey challenge exposed owner scalar query owners environment before held result supported


/-- Every actual full Finish callback supplies its session invariant internally. -/
theorem finish_handler_atom_session_invariant (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query owners environment before)) :
    AtomSessionInvariant result.2.2 := by
  rcases query with unitQuery | ⟨savedOwner, scalar, query⟩
  · cases unitQuery
    exact finish_prepare_atom_session_invariant setup index packet owners environment before held result supported
  · cases query with
    | inl query => exact finish_driver_atom_session_invariant setup selected pairs publicKey challenge exposed savedOwner scalar rootIndex query owners environment before held result supported
    | inr ready => exact finish_post_atom_session_invariant setup.source index savedOwner ready owners environment before held result supported

/-- The full original adaptive Finish client preserves the session invariant on its actual reached state. -/
theorem finish_body_atom_session_invariant (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before)) :
    AtomSessionInvariant result.2.2 :=
  beacon_atom_session_program _ (finish_handler_atom_session_invariant setup selected pairs publicKey challenge exposed rootIndex index packet)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client owners environment before held result supported

/-- Actual observed Finish commits owners into the current reached native state without resetting the session/provider fields. -/
theorem finish_observed_atom_session_invariant (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : AtomSessionInvariant before.2)
    (result : RustM (Option Pqxdh.Bytes) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    AtomSessionInvariant result.2.2 := by
  rw [Component.BeaconFinish.observed_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_body_atom_session_invariant setup selected pairs publicKey challenge exposed rootIndex index packet
    (maskNative before.2.1.1).beacons (envPart (maskNative before.2.1.1).server.world)
    (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) held original originalSupported

/-- The actual public Finish retains the internal session/provider condition on all returned outcomes. -/
theorem finish_atom_session_invariant (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) (held : AtomSessionInvariant before)
    (result : (RustM (Option Pqxdh.Bytes) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before)) :
    AtomSessionInvariant result.2 := by
  rw [Component.BeaconFinish.finish_run] at supported
  simp only [support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact finish_observed_atom_session_invariant setup selected pairs publicKey challenge exposed rootIndex index packet ([], before) held original originalSupported

/-- The actual typed Finish supplies all local session callbacks internally and retains its complete observed result. -/
theorem typed_finish_atom_session_invariant [AdapterSealPrimitive.Operations] {E : Type}
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : AtomSessionInvariant before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.finish index packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.finish index packet))).run before)) :
    AtomSessionInvariant result.2.2 :=
  finish_observed_atom_session_invariant cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed rootIndex index packet
    before held result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_atom_session_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_atom_session_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_atom_session_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_atom_session_invariant includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_authentication_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_driver_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_kernel_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_atom_session_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_handler_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_atom_session_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_finish_atom_session_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_atom_session_invariant]
