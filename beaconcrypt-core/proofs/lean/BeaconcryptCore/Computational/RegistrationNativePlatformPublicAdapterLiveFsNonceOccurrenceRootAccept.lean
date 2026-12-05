-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootServer

/-! Actual authentication, replay-aware retention and frontend side operations preserve the internal root table and memo. The same callbacks close the complete observed, public and typed Accept execution at its actual root index, keeping every reached state and optional/failure result. Local callback facts are supplied internally and are not endpoint conditions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A E I : Type} {base : OracleSpec I}

/-- Masking the actual reached Native retains its root invariant after the original full body. -/
theorem finish_native_root_state_invariant (index : Nat) (work : ServiceM n source P KemSK A)
    (before : State n source P KemSK)
    (steps : ∀ actual, actual ∈ support (work.run before) → RootStateInvariant index actual.2)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((Component.finishNative work).run before)) : RootStateInvariant index result.2 := by
  change result ∈ support ((fun actual =>
    (actual.1, ((maskNative actual.2.1.1, actual.2.1.2), actual.2.2))) <$> work.run before) at supported
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact steps actual actualSupported

/-- Actual frontend work commits only its returned frontend fields over the SAME reached root fields. -/
theorem frontend_root_state_program (index : Nat)
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (ServiceM n source P KemSK) A)
    (steps : ∀ frontend before, RootStateInvariant index before → ∀ result,
      result ∈ support ((work.run frontend).run before) → RootStateInvariant index result.2)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((frontendWork work).run before)) : RootStateInvariant index result.2 := by
  simp only [frontendWork, StateT.run_bind, get_native_run, put_native_run,
    StateT.run_pure, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, queried, continued⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst result
  refine steps _ _ ?_ actual queried
  exact held

section
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The original authentication keeps its real World effects and all Rust branches while retaining root state. -/
theorem server_authentication_root_state_invariant (index : Nat) (crypto : Pqxdh.Crypto)
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.authentication crypto verify pin packet).run before)) :
    RootStateInvariant index result.2 := by
  apply finish_native_root_state_invariant index _ before _ result supported
  intro actual actualSupported
  exact service_root_state_invariant Component.World.queries index
    (fun query entering prior returned queried => world_root_state_invariant index _ entering prior returned queried)
    _ before held actual actualSupported

end

/-- The real replay-aware retention and its current frontend join preserve root state on every result. -/
theorem server_retain_root_state_invariant (index : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    RootStateInvariant index result.2 := by
  apply frontend_root_state_program index _ _ before held result supported
  intro frontend entering prior returned returnedSupported
  simp only [StateT.run, StateT.lift, mem_support_bind_iff] at returnedSupported
  obtain ⟨actual, _, continued⟩ := returnedSupported
  simp only [support_pure, Set.mem_singleton_iff] at continued
  subst returned
  exact prior

private theorem observed_root_body (index : Nat) (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (steps : ∀ actual, actual ∈ support (work.run before.2) → RootStateInvariant index actual.2)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    RootStateInvariant index result.2.2 := by
  simp only [support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact steps actual actualSupported

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

section
attribute [local irreducible] Component.ServerAccept.authentication

/-- Every actual Accept boundary operation supplies its root-state preservation internally. -/
theorem server_side_root_state_invariant (reserveRegistration : StateT P ProbComp Bool) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant index before.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.side setup reserveRegistration query).run before)) :
    RootStateInvariant index result.2.2 := by
  cases query with
  | view =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (⟨current.server.control, current.server.consumed⟩ :
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)).run before.2) at supported
    apply observed_root_body index _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact held
  | tick =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      putNative {current with parsedAccepts := current.parsedAccepts + 1}).run before.2) at supported
    apply observed_root_body index _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, put_native_run, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact held
  | pin =>
    change result ∈ support ((fun actual : RustM (core.option.Option session.ServerAuthenticationPin) × State n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$> (do
      let current ← getNative
      pure (.ok (.Some current.server.pin) : RustM (core.option.Option session.ServerAuthenticationPin))).run before.2) at supported
    apply observed_root_body index _ before _ result supported
    intro actual actualSupported
    simp only [StateT.run_bind, get_native_run, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at actualSupported
    subst actual
    exact held
  | authenticate pin packet =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (Component.ServerAccept.authentication setup.source.crypto source.verify pin packet).run before.2) at supported
    exact observed_root_body index _ before
      (server_authentication_root_state_invariant index setup.source.crypto source.verify pin packet before.2 held) result supported
  | reserve =>
    change result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$>
      (platformWork reserveRegistration).run before.2) at supported
    exact observed_root_body index _ before
      (platform_root_state_invariant index reserveRegistration before.2 held) result supported

end

/-- Root, ordinary, replay-retention and boundary callbacks close the SAME actual Current handler. -/
theorem server_accept_handler_root_state_invariant (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.acceptHandler setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex query).run before)) :
    RootStateInvariant rootIndex result.2.2 := by
  rcases query with ((query | ready) | query)
  · exact server_driver_root_state_invariant setup checks representation seed selected pairs publicKey challenge exposed
      rootIndex query before held result supported
  · change result ∈ support ((fun actual : RustM (Option Nat) × State n source P KemSK =>
      (actual.1, (before.1, actual.2))) <$> (Component.ServerAccept.retain ready).run before.2) at supported
    exact observed_root_body rootIndex _ before
      (server_retain_root_state_invariant rootIndex ready before.2 held) result supported
  · exact server_side_root_state_invariant setup reserveRegistration rootIndex query before held result supported

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- Literal actual observed Accept preserves the invariant for arbitrary entering observation data. -/
theorem server_accept_observed_root_state_invariant (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (packet : registration.InitPacket) (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.ServerAccept.observed setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    RootStateInvariant rootIndex result.2.2 :=
  observed_root_state_program rootIndex _
    (server_accept_handler_root_state_invariant setup checks representation seed selected pairs publicKey challenge exposed
      reserveRegistration rootIndex) _ before held result supported

/-- Public Accept erases only its local observation carrier while retaining the SAME reached native roots and memo. -/
theorem server_accept_root_state_invariant (reserveRegistration : StateT P ProbComp Bool) (rootIndex : Nat)
    (packet : registration.InitPacket) (before : State n source P KemSK) (held : RootStateInvariant rootIndex before)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × State n source P KemSK)
    (supported : result ∈ support ((Component.ServerAccept.accept setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) : RootStateInvariant rootIndex result.2 := by
  simp only [Component.ServerAccept.accept, StateT.run, support_map] at supported
  obtain ⟨actual, actualSupported, rfl⟩ := supported
  exact server_accept_observed_root_state_invariant setup checks representation seed selected pairs publicKey challenge exposed
    reserveRegistration rootIndex packet ([], before) held actual actualSupported

/-- Actual typed Accept uses that same observed computation and keeps the full reached root state. -/
theorem typed_accept_root_state_invariant [AdapterSealPrimitive.Operations]
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant rootIndex before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.accept packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.accept packet))).run before)) :
    RootStateInvariant rootIndex result.2.2 :=
  server_accept_observed_root_state_invariant cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet before held result supported
end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_root_state_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_root_state_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_root_state_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_root_state_program includes [mem_support_bind_iff]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_native_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.frontend_root_state_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_authentication_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_driver_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_retain_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_side_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.observed_root_state_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_handler_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_accept_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_accept_observed_root_state_invariant]
