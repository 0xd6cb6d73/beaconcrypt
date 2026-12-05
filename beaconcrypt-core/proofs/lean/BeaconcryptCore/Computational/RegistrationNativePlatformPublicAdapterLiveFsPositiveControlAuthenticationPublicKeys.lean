-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRoutingTranscript
/-! Actual shared authentication cache and public verified-key fields from the SAME H support. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Only the actual shared hash cache is projected; all other reached H fields remain in the original run. -/
def authenticationSharedH (before : StateH n source P KemSK) : RawCtxSharedPrimitive.SharedState Unit :=
  ((), sharedCacheH before)

private theorem authentication_coins_run {A : Type} (service : QueryImpl CellService.Spec ProbComp)
    (work : ProbComp A) :
    simulateQ (service + CellService.coins) (simulateQ coins work) = work := by
  have same : (service + CellService.coins) ∘ₛ coins = QueryImpl.id' unifSpec := by
    funext query
    rw [QueryImpl.apply_compose, coins, simulateQ_spec_query]
    rfl
  rw [← QueryImpl.simulateQ_compose, same, simulateQ_id']

private theorem authentication_sampled_result {A : Type} (service : QueryImpl CellService.Spec ProbComp)
    (work : ProbComp A) (before : WorldH n) :
    Prod.fst <$> simulateQ (service + CellService.coins) ((sampledH work).run before) = work := by
  simp only [sampledH, StateT.run, bind_pure_comp,
    simulateQ_map, Functor.map_map]
  rw [authentication_coins_run]
  exact PqxdhRecordLiftWorld.countCoin_forget work before.primitive.1.uniform

private theorem authentication_map_state_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (work before >>= fun actual => pure (f actual.1, actual.2)) = _
  simp only [bind_pure_comp]

/-- The literal actual H World hash retains the SAME complete ROM reply/cache pair with its original coin draws. -/
theorem authentication_world_hash_run (service : QueryImpl CellService.Spec ProbComp)
    (bytes : Pqxdh.Bytes) (before : WorldH n) :
    (fun actual => (actual.1, actual.2.primitive.2)) <$>
      simulateQ (service + CellService.coins) ((effectsH (.inr (.hash bytes))).run before) =
      (CtxRomAuth.ctxRandomOracle ((), bytes)).run before.primitive.2 := by
  simp only [effectsH, capabilityH, StateT.run,
    bind_pure_comp, simulateQ_map, Functor.map_map]
  exact authentication_sampled_result service _ (chargeKindH _ before)

/-- Every actual authentication callback projects to the original shared interpreter at the SAME cache; writer/KDF callbacks are retained generically and are not invoked by this interface. -/
theorem authentication_callback_shared_run (service : QueryImpl CellService.Spec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (writer : RawCtxMixedShared.Writer)
    (kdf : QueryImpl RawCtxSharedPrimitive.KdfSpec
      (StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp))
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : StateH n source P KemSK) :
    (fun actual => (actual.1, authenticationSharedH actual.2)) <$>
      simulateQ (service + CellService.coins) ((authenticationCallbacksH crypto verify query).run before) =
      ((RegistrationAuthenticationShared.implementation crypto verify writer kdf query).run (authenticationSharedH before)) := by
  cases query with
  | hash request =>
    dsimp only [OracleSpec.Range, RegistrationAuthenticationExecutor.Spec] at *
    rw [RegistrationAuthenticationShared.hash_exact]
    dsimp only [RawCtxSharedPrimitive.SharedState]
    simp only [authenticationCallbacksH,
      bind_pure_comp, authentication_map_state_apply, simulateQ_map, Functor.map_map, worldWorkH, nativeWorkH, StateT.run,
      authenticationSharedH, sharedCacheH]
    have same := congrArg
      (fun work => (fun actual => (core.option.Option.Some (RegistrationAuthenticationShared.digestArray actual.1), ((), actual.2))) <$> work)
      (authentication_world_hash_run service (RegistrationInputs.hashBytes request) before.1.1.server.world.world)
    simp only [StateT.run, Functor.map_map] at same
    convert same using 1
    rfl
  | mldsa request =>
    rw [RegistrationAuthenticationShared.mldsa_exact]
    simp only [authenticationCallbacksH, StateT.run_pure, simulateQ_pure, map_pure]
    rfl
  | ed25519 request =>
    rw [RegistrationAuthenticationShared.ed25519_exact]
    simp only [authenticationCallbacksH, StateT.run_pure, simulateQ_pure, map_pure]

/-- The SAME complete authentication program projects its real reply/cache to the original shared interpreter. -/
theorem authentication_program_shared_run {A : Type} (service : QueryImpl CellService.Spec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (writer : RawCtxMixedShared.Writer)
    (kdf : QueryImpl RawCtxSharedPrimitive.KdfSpec
      (StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp))
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) (before : StateH n source P KemSK) :
    (fun actual => (actual.1, authenticationSharedH actual.2)) <$>
      simulateQ (service + CellService.coins)
        ((simulateQ (authenticationCallbacksH crypto verify) work).run before) =
      (simulateQ (RegistrationAuthenticationShared.implementation crypto verify writer kdf) work).run
        (authenticationSharedH before) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  apply OracleComp.map_run_simulateQ_eq_of_query_map_eq
  intro query state
  exact authentication_callback_shared_run service crypto verify writer kdf query state

/-- Actual pin-bound H authentication has the SAME complete Rust reply and shared-cache projection after its real native mask. -/
theorem authenticate_shared_run (service : QueryImpl CellService.Spec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (writer : RawCtxMixedShared.Writer)
    (kdf : QueryImpl RawCtxSharedPrimitive.KdfSpec
      (StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp))
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK) :
    (fun actual => (actual.1, authenticationSharedH actual.2)) <$>
      simulateQ (service + CellService.coins) ((authenticateH crypto verify pin packet).run before) =
      (RegistrationAuthenticationShared.begin crypto verify writer kdf pin packet).run
        (authenticationSharedH before) := by
  simp only [authenticateH, finishNativeH, StateT.run, simulateQ_map, Functor.map_map]
  exact authentication_program_shared_run service crypto verify writer kdf
    (RegistrationAuthenticationExecutor.begin pin packet) before

attribute [local irreducible] RegistrationAuthenticationExecutor.begin

/-- The SAME actually accepted H result supplies the public source-verified tuple; no successful source witness is supplied by a caller. -/
theorem authenticate_accepted_keys (service : QueryImpl CellService.Spec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (writer : RawCtxMixedShared.Writer)
    (kdf : QueryImpl RawCtxSharedPrimitive.KdfSpec
      (StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp))
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : StateH n source P KemSK)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      (simulateQ (service + CellService.coins) ((authenticateH crypto verify pin packet).run before))) :
    PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate packet) =
      some ((RegistrationRootInput.verified packet authenticated).identity,
        (RegistrationRootInput.verified packet authenticated).keys) := by
  have member : (.ok (events, .Accepted authenticated), authenticationSharedH after) ∈ support
      ((RegistrationAuthenticationShared.begin crypto verify writer kdf pin packet).run
        (authenticationSharedH before)) := by
    rw [← authenticate_shared_run service crypto verify writer kdf pin packet before, support_map]
    exact Set.mem_image_of_mem _ supported
  exact RegistrationRootInput.accepted_source crypto verify writer kdf pin packet
    (authenticationSharedH before) (authenticationSharedH after) events authenticated member

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticationSharedH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticationSharedH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_world_hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_world_hash_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callback_shared_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callback_shared_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_program_shared_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_program_shared_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_shared_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_shared_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_accepted_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_accepted_keys
