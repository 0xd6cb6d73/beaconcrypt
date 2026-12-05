-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver

/-! The original authentication boundary uses only its actual hash and pure verification callbacks. Reference retention changes local frontend fields over the same reached Native. Every concrete Server side request then preserves the installed Server floor with its actual observations, platform outcomes and refusal states retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}

private theorem raw_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((Component.World.queries (.inr (.hash bytes))).run before)) :
    ServerFloorH result.2.1.1 := by
  let mapped : CtxDigest × State n source P KemSK :=
    (result.1, ((maskNative result.2.1.1, result.2.1.2), result.2.2))
  have supported : mapped ∈ support ((Component.World.maskedQueries (.inr (.hash bytes))).run before) := by
    change mapped ∈ support (((_ : (CtxDigest × State n source P KemSK) → _) <$>
      (Component.World.queries (.inr (.hash bytes))).run before))
    rw [support_map]
    exact ⟨result, reached, rfl⟩
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash bytes before held mapped supported

private theorem authentication_query (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × State n source P KemSK)
    (reached : result ∈ support ((simulateQ Component.World.queries
      (Component.ServerAccept.authenticationCalls crypto verify query)).run before)) : ServerFloorH result.2.1.1 := by
  cases query with
  | hash request =>
      simp only [Component.ServerAccept.authenticationCalls, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨hashed, called, returned⟩ := reached
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      exact raw_hash (RegistrationInputs.hashBytes request) before held hashed called
  | mldsa request =>
      change result ∈ support (pure (_, before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | ed25519 request =>
      change result ∈ support (pure (_, before) : OracleComp ServiceSpec _) at reached
      simp only [support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held

private theorem authentication_program (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ Component.World.queries
      (simulateQ (Component.ServerAccept.authenticationCalls crypto verify) work)).run before)) :
    ServerFloorH result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (authentication_query crypto verify query before held middle called) result continued

private theorem finished_floor (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((Component.finishNative work).run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.finishNative, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before held actual called

section ConcreteAuthentication
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The actual authentication executor supplies every hash/pure-verification callback floor internally. -/
theorem authentication (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.authentication crypto verify pin packet).run before)) :
    ServerFloorH result.2.1.1 := by
  unfold Component.ServerAccept.authentication at reached
  exact finished_floor
    (simulateQ Component.World.queries (simulateQ (Component.ServerAccept.authenticationCalls crypto verify)
      (RegistrationAuthenticationExecutor.begin pin packet)))
    (authentication_program crypto verify (RegistrationAuthenticationExecutor.begin pin packet))
    before held result reached

end ConcreteAuthentication

private theorem frontend_commit
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State (ServiceM n source P KemSK) A)
    (body : ∀ front before, ServerFloorH before.1.1 →
      ∀ result ∈ support ((work.run front).run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((frontendWork work).run before)) : ServerFloorH result.2.1.1 := by
  simp only [frontendWork, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨entered, got, executed, ran, current, read, stored, put, returned⟩ := reached
  have enteredFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before held entered got).2
  have executedFloor := body _ entered.2 enteredFloor executed ran
  have currentFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native executed.2 executedFloor current read).1
  have storedFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native
    ({current.1 with server := withFrontend current.1.server executed.1.2} : Native n source P)
    currentFloor current.2 stored put
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact storedFloor

/-- Actual reference retention commits its original frontend result over the same reached Native. -/
theorem retain (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (Option Nat) × State n source P KemSK)
    (reached : result ∈ support ((Component.ServerAccept.retain ready).run before)) : ServerFloorH result.2.1.1 := by
  apply frontend_commit _ ?_ before held result reached
  intro front state initial actual ran
  change actual ∈ support (((StateT.lift (simulateQ ctxQueries (simulateQ Known.coin
    ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run front))) :
      ServiceM n source P KemSK _).run state)) at ran
  rw [StateT.run_lift] at ran
  simp only [bind_pure_comp] at ran
  rw [support_map] at ran
  obtain ⟨called, _supported, rfl⟩ := ran
  exact initial

private theorem observe_floor (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (held : ServerFloorH before.2.1.1)
    (result : A × (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    ServerFloorH result.2.2.1.1 := by
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 held actual called

section ConcreteSide
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- Every actual Server side request supplies its concrete preservation law and retains its actual observation carrier. -/
theorem side (setup : PqxdhServerAuthExperiment.Setup base KemSK) (reserveRegistration : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK)
    (held : ServerFloorH before.2.1.1)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((Component.ServerAccept.side setup reserveRegistration query).run before)) :
    ServerFloorH result.2.2.1.1 := by
  cases query with
  | view =>
      apply observe_floor _ ?_ before held result reached
      intro state initial actual ran
      simp only [StateT.run_bind, mem_support_bind_iff] at ran
      obtain ⟨entered, got, returned⟩ := ran
      have actualFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native state initial entered got).2
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst actual
      exact actualFloor
  | tick =>
      apply observe_floor _ ?_ before held result reached
      intro state initial actual ran
      simp only [StateT.run_bind, mem_support_bind_iff] at ran
      obtain ⟨entered, got, put⟩ := ran
      have actualFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native state initial entered got).1
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native
        ({entered.1 with parsedAccepts := entered.1.parsedAccepts + 1} : Native n source P) actualFloor entered.2 actual put
  | pin =>
      apply observe_floor _ ?_ before held result reached
      intro state initial actual ran
      simp only [StateT.run_bind, mem_support_bind_iff] at ran
      obtain ⟨entered, got, returned⟩ := ran
      have actualFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native state initial entered got).2
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst actual
      exact actualFloor
  | authenticate pin packet =>
      simp only [Component.ServerAccept.side] at reached
      exact observe_floor (Component.ServerAccept.authentication setup.source.crypto source.verify pin packet)
        (authentication setup.source.crypto source.verify pin packet) before held result reached
  | reserve =>
      exact observe_floor _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform reserveRegistration)
        before held result reached

end ConcreteSide

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.authentication

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.authentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.retain

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.retain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.side

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.side includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorSide.authentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native]
