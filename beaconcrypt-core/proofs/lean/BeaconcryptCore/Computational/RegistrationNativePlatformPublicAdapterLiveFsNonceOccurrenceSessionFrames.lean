-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionInvariant

/-! Actual World, platform, routed-provider and root callbacks retain the same native server session list while preserving the real provider lifetime. These facts compose over full adaptive service and observed runs; later actual Accept composition supplies its own callbacks rather than introducing a client frame premise. -/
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

/-- Real lower World effects keep the session list and provider while retaining every actual World effect. -/
theorem world_session_provider_frame (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, provider_extends_refl _⟩

/-- Actual platform effects preserve the same sessions and provider on their full returned state. -/
theorem platform_session_provider_frame (work : StateT P ProbComp A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, provider_extends_refl _⟩

/-- Every actual routed KEM query keeps the native session list and supplies its real append-only provider lifetime. -/
theorem routed_session_provider_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  constructor
  · rcases query with (query | query)
    · cases query <;> exact congrArg (fun native => native.server.sessions) (component_provider_native_frame _ before result supported)
    · cases query with
      | inl query => exact congrArg (fun native => native.server.sessions) (component_provider_native_frame _ before result supported)
      | inr key =>
        cases exposed <;> exact congrArg (fun native => native.server.sessions) (component_provider_native_frame _ before result supported)
  · exact component_provider_extends setup selected pairs publicKey challenge exposed query before result supported

/-- Masked World queries retain sessions and provider while keeping their actual lower updates. -/
theorem world_query_session_provider_frame (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries query).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [Component.World.maskedQueries, Component.finishNative, Component.World.queries,
    worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact ⟨rfl, provider_extends_refl _⟩

/-- Root hits, misses, known calls and refused requests keep the same sessions and provider, including optional failure. -/
theorem root_leaf_session_provider_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : State n source P KemSK) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  simp only [rootLeaf, StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [ite_eq_left admitted] at supported
    cases word with
    | literal value =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, provider_extends_refl _⟩
    | atom =>
      rw [mem_support_bind_iff] at supported
      obtain ⟨reply, _, supported⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at supported
      subst result
      cases reply.1 <;> exact ⟨rfl, provider_extends_refl _⟩
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, provider_extends_refl _⟩

/-- Actual root observations preserve the same session/provider frame on their complete observed result. -/
theorem root_program_session_provider_frame (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((rootProgram hmac index query).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, reached⟩, queried, supported⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact root_leaf_session_provider_frame hmac index _ _ before.2 (reply, reached) queried

/-- Concrete same-result session/provider steps compose through arbitrary adaptive service work. -/
theorem service_session_provider_frame {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec (ServiceM n source P KemSK))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1)
    (work : OracleComp spec A) (before : State n source P KemSK) (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ ProviderExtends before.1.2.1 result.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, provider_extends_refl _⟩
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    have first := steps query before (reply, reached) queried
    have second := ih reply reached result continued
    exact ⟨second.1.trans first.1, provider_extends_trans _ _ _ first.2 second.2⟩

/-- Observed callback frames compose while retaining every actual observation and reached Word state. -/
theorem observed_session_provider_frame {ι : Type} {spec : OracleSpec ι}
    (implementation : QueryImpl spec
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec)))
    (steps : ∀ query before result, result ∈ support ((implementation query).run before) →
      result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1)
    (work : OracleComp spec A) (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ ProviderExtends before.2.1.2.1 result.2.2.1.2.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨rfl, provider_extends_refl _⟩
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    have first := steps query before (reply, reached) queried
    have second := ih reply reached result continued
    exact ⟨second.1.trans first.1, provider_extends_trans _ _ _ first.2 second.2⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_session_provider_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_session_provider_frame includes [support_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_session_provider_frame includes [support_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_native_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_session_provider_frame includes [support_map, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_session_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_extends_trans]
