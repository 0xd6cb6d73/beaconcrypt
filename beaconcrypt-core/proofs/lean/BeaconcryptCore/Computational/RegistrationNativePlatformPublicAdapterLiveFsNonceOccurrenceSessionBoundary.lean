-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSessionRetention

/-! Actual Accept authentication and all view, tick, pin and reservation boundary operations retain the SAME native session list and exact provider. They keep their real World, platform, observation and Rust outcomes. The full Current controller still supplies the origin-sensitive connection between its actual entry result and retention. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A I : Type} {base : OracleSpec I}

private theorem finish_native_sessions (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK)
    (frames : ∀ actual, actual ∈ support (work.run before) → actual.2.1.1.server.sessions = before.1.1.server.sessions)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.finishNative work).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions := by
  change result ∈ support ((fun actual =>
    (actual.1, ((maskNative actual.2.1.1, actual.2.1.2), actual.2.2))) <$> work.run before) at supported
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact frames actual actualSupported

section
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Real authentication retains sessions/provider while executing every original verification and World effect. -/
theorem server_authentication_session_provider_frame (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : State n source P KemSK)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.authentication crypto verify pin packet).run before)) :
    result.2.1.1.server.sessions = before.1.1.server.sessions ∧ result.2.1.2.1 = before.1.2.1 := by
  constructor
  · apply finish_native_sessions _ before _ result supported
    intro actual actualSupported
    exact (service_session_provider_frame Component.World.queries
      (fun _ entering returned queried => world_session_provider_frame _ entering returned queried)
      _ before actual actualSupported).1
  · exact (server_authentication_owner_provider_frame crypto verify pin packet before result supported).2

end

private theorem observed_session_body (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (frames : ∀ actual, actual ∈ support (work.run before.2) →
      actual.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ actual.2.1.2.1 = before.2.1.2.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact frames actual actualSupported

section
attribute [local irreducible] Component.ServerAccept.authentication

/-- Every actual non-retention boundary case supplies its own exact session/provider frame on the full observed result. -/
theorem server_side_session_provider_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.side setup reserveRegistration query).run before)) :
    result.2.2.1.1.server.sessions = before.2.1.1.server.sessions ∧ result.2.2.1.2.1 = before.2.1.2.1 := by
  cases query with
  | view =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (⟨current.server.control, current.server.consumed⟩ :
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)).run before.2) at supported
    apply observed_session_body _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact ⟨rfl, rfl⟩
  | tick =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      putNative {current with parsedAccepts := current.parsedAccepts + 1}).run before.2) at supported
    apply observed_session_body _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, put_native_run, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact ⟨rfl, rfl⟩
  | pin =>
    change result ∈ support ((fun actual : RustM (core.option.Option session.ServerAuthenticationPin) × State n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (.ok (.Some current.server.pin) : RustM (core.option.Option session.ServerAuthenticationPin))).run before.2) at supported
    apply observed_session_body _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact ⟨rfl, rfl⟩
  | authenticate pin packet =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.authentication setup.source.crypto source.verify pin packet).run before.2) at supported
    exact observed_session_body _ before
      (server_authentication_session_provider_frame setup.source.crypto source.verify pin packet before.2) result supported
  | reserve =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (platformWork reserveRegistration).run before.2) at supported
    apply observed_session_body _ before _ result supported
    intro actual actualSupported
    have framed := platform_session_provider_frame reserveRegistration before.2 actual actualSupported
    have provider := record_platform_owner_provider_frame reserveRegistration before.2 actual actualSupported
    exact ⟨framed.1, provider.2⟩
end
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_session_provider_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_session_provider_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_session_provider_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_owner_provider_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_session_provider_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_session_provider_frame, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_platform_owner_provider_frame]
