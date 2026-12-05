-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotFinishOrigin

/-! Complete Accept retains public routes and all previously established kernels through its original authentication, store, driver and observed wrappers. Every native callback is supplied internally, with original refusal and platform outcomes retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers (Retains retains_refl retains_trans)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem raw_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((Component.World.queries (.inr (.hash bytes))).run before)) :
    Retains result.2.1.1 before.1.1 := by
  let mapped : CtxDigest × State n source P KemSK :=
    (result.1, ((maskNative result.2.1.1, result.2.1.2), result.2.2))
  have supported : mapped ∈ support ((Component.World.maskedQueries (.inr (.hash bytes))).run before) := by
    change mapped ∈ support (((_ : (CtxDigest × State n source P KemSK) → _) <$> _))
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.world_beacons
      (.inr (.hash bytes)) before mapped supported,
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing _ _
      (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.public_hash bytes before mapped supported)⟩

private theorem authentication_query (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (before : State n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × State n source P KemSK)
    (reached : result ∈ support ((simulateQ Component.World.queries
      (Component.ServerAccept.authenticationCalls crypto verify query)).run before)) :
    Retains result.2.1.1 before.1.1 := by
  cases query with
  | hash request =>
      simp only [Component.ServerAccept.authenticationCalls, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨hashed, called, returned⟩ := reached
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      exact raw_hash (RegistrationInputs.hashBytes request) before hashed called
  | mldsa request =>
      change result ∈ support (pure (_, before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact retains_refl _
  | ed25519 request =>
      change result ∈ support (pure (_, before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact retains_refl _

private theorem authentication_program (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (before : State n source P KemSK) (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ Component.World.queries
      (simulateQ (Component.ServerAccept.authenticationCalls crypto verify) work)).run before)) :
    Retains result.2.1.1 before.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact retains_refl _
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact retains_trans _ _ _ (ih middle.1 middle.2 result continued)
        (authentication_query crypto verify query before middle called)

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The actual authentication executor retains all routes and old kernels for every verification outcome. -/
theorem authentication (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : State n source P KemSK)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.authentication crypto verify pin packet).run before)) :
    Retains result.2.1.1 before.1.1 := by
  unfold Component.ServerAccept.authentication at reached
  simp only [Component.finishNative, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact authentication_program crypto verify (RegistrationAuthenticationExecutor.begin pin packet) before actual called

/-- Reference retention changes only frontend fields and retains every original public kernel and route. -/
theorem retain (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.retain ready).run before)) :
    Retains result.2.1.1 before.1.1 := by
  change result ∈ support ((frontendWork (fun front => StateT.lift
    (simulateQ ctxQueries (simulateQ Known.coin
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run front))))).run before) at reached
  rw [frontend_work_run] at reached
  simp only [StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  exact ⟨rfl, fun owner current present => ⟨current, present, fun _ aligned => aligned⟩⟩

private theorem observed (work : ServiceM n source P KemSK A)
    (body : ∀ before result, result ∈ support (work.run before) → Retains result.2.1.1 before.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    Retains result.2.2.1.1 before.2.1.1 := by
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 actual called

/-- Every original Server side request retains routes and established kernels in its actual observed poststate. -/
theorem side (setup : PqxdhServerAuthExperiment.Setup base KemSK) (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.side setup reserveRegistration query).run before)) :
    Retains result.2.2.1.1 before.2.1.1 := by
  cases query with
  | view =>
      apply observed _ ?_ before result reached
      intro state actual ran
      simp only [StateT.run_bind, get_native_run, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact retains_refl _
  | tick =>
      apply observed _ ?_ before result reached
      intro state actual ran
      simp only [StateT.run_bind, get_native_run, put_native_run, pure_bind,
        support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact retains_refl _
  | pin =>
      apply observed _ ?_ before result reached
      intro state actual ran
      simp only [StateT.run_bind, get_native_run, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact retains_refl _
  | authenticate pin packet =>
      exact observed _ (authentication setup.source.crypto source.verify pin packet) before result reached
  | reserve =>
      exact observed _ (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.platform reserveRegistration)
        before result reached

/-- A supported stateful interpretation retains the exact underlying free-program result. -/
theorem supported_program {J B S : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT S (OracleComp ServiceSpec))) (work : OracleComp spec B)
    (before : S) (result : B × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset implementation work before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, reached, rfl⟩

/-- The actual query scope composes route and kernel transport on each same reached native state. -/
theorem scoped_retains {J B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (allowed : J → Prop)
    (step : ∀ query, allowed query → ∀ before result,
      result ∈ support ((implementation query).run before) → Retains result.2.1.1 before.1.1)
    (work : OracleComp spec B) (scope : AllQueriesSatisfy work allowed)
    (before : State n source P KemSK) (result : B × State n source P KemSK)
    (reached : result ∈ support ((simulateQ implementation work).run before)) :
    Retains result.2.1.1 before.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact retains_refl _
  | query_bind query suffix ih =>
      obtain ⟨selected, remaining⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp scope
      rw [OracleComp.run_simulateQ_query_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact retains_trans _ _ _ (ih middle.1 (remaining middle.1) middle.2 result continued)
        (step query selected before middle called)

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (reserveRegistration : StateT P ProbComp Bool)

/-- The complete original Accept handler internally supplies each concrete driver, retention and side law. -/
theorem handler (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.acceptHandler setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex query).run before)) :
    Retains result.2.2.1.1 before.2.1.1 := by
  rcases query with (query | ready) | query
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_driver setup checks representation seed
      selected pairs publicKey challenge exposed rootIndex query before result reached
  · exact observed _ (retain ready) before result reached
  · exact side setup reserveRegistration query before result reached

private theorem program (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((simulateQ (Component.ServerAccept.acceptHandler setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex) work).run before)) :
    Retains result.2.2.1.1 before.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact retains_refl _
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact retains_trans _ _ _ (ih middle.1 middle.2 result continued)
        (handler setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
          rootIndex query before middle called)

/-- The actual observed Accept controller preserves every established directional kernel, with all original observations retained. -/
theorem accept_observed (rootIndex : Nat) (packet : registration.InitPacket)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RustM (Option Nat) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.observed setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    Retains result.2.2.1.1 before.2.1.1 := by
  unfold Component.ServerAccept.observed at reached
  exact program setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    rootIndex (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) before result reached

/-- Public Accept keeps its actual ordered observations and the same reached native kernel association. -/
theorem accept (rootIndex : Nat) (packet : registration.InitPacket)
    (before : State n source P KemSK)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.accept setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    Retains result.2.1.1 before.1.1 := by
  simp only [Component.ServerAccept.accept, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact accept_observed setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
    rootIndex packet ([], before) actual called

/-- Accept leaves existing client root entries aligned with their actual native kernels, on every outcome. -/
theorem accept_client
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (rootIndex : Nat) (packet : registration.InitPacket)
    (before : State n source P KemSK)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before.1.1)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.accept setup checks representation seed selected pairs
      publicKey challenge exposed reserveRegistration rootIndex packet).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client result.2.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.1.1 _ held (accept setup checks representation seed selected pairs publicKey challenge exposed
      reserveRegistration rootIndex packet before result reached).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.authentication

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.authentication includes [
  BeaconcryptCore.Computational.RegistrationAuthenticationExecutor.begin]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.retain

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.retain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontend_work_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.side

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.side includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.authentication]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.supported_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.supported_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.supported_program includes [
  OracleComp.support_simulateQ_run'_subset]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.scoped_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.scoped_retains

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.scoped_retains includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.retains_trans]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.handler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_driver]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_observed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_observed includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.handler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_observed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.accept]
