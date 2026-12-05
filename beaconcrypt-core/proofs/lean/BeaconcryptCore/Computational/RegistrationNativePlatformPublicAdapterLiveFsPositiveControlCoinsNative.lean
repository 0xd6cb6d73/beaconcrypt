-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsLenses
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsEffects
/-! Actual root-reference, native backend, authentication and replay-aware retention leaves use only original source coins. Literal HMAC roots remain pure, atom roots keep their cache ordinal, and every result, observation and reached state is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Root leaves keep their original admission, literal/atom handling and complete receipt state. -/
theorem root_leaf_only (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (state : StateH n source P KemSK) :
    ((rootLeafH hmac index request word).run state).AllQueriesSatisfy OnlyCoins := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value => simp [rootLeafH, admitted, StateT.run]
    | atom =>
      simp only [rootLeafH, admitted, ↓reduceIte, StateT.run]
      exact allQueriesSatisfy_bind (onlyCoins_map _ _ (root_only index _ state.2))
        (fun _ => allQueriesSatisfy_pure _ _)
  · simp [rootLeafH, admitted, StateT.run]

/-- The actual root driver adds its original observation without discarding the reached leaf state. -/
theorem root_program_only (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((rootProgramH hmac index query).run state).AllQueriesSatisfy OnlyCoins :=
  allQueriesSatisfy_bind (root_leaf_only hmac index _ _ state.2) (fun _ => allQueriesSatisfy_pure _ _)

/-- Ordinary Server primitives keep the complete original backend ProbComp under the coin embedding. -/
theorem primitive_other_only (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (state : StateH n source P KemSK) :
    ((primitiveOtherH setup checks representation seed query).run state).AllQueriesSatisfy OnlyCoins :=
  finish_native_only _ (native_only _ (fun _ => onlyCoins_map _ _ (coins_only _))) state

/-- Actual authentication uses shared World hashing or pure original signature verification. -/
theorem authentication_callbacks_only (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (state : StateH n source P KemSK) :
    ((authenticationCallbacksH crypto verify query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .hash _ => state_bind_only _ _ (world_only _ (effects_only _))
        (fun _ _ => allQueriesSatisfy_pure _ _) state
    | .mldsa _ => allQueriesSatisfy_pure _ _
    | .ed25519 _ => allQueriesSatisfy_pure _ _

/-- The full unchanged pin-bound authentication controller preserves every reached outcome under the certificate. -/
theorem authenticate_only (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (state : StateH n source P KemSK) :
    ((authenticateH crypto verify pin packet).run state).AllQueriesSatisfy OnlyCoins :=
  finish_native_only _ (onlyCoins_simulate_run _ (authentication_callbacks_only crypto verify) _) state

/-- Replay-aware retention executes the original store, including both fresh and already-consumed outcomes. -/
theorem retain_only (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (state : StateH n source P KemSK) :
    ((retainReferenceH ready).run state).AllQueriesSatisfy OnlyCoins :=
  frontend_lens_only _ (fun _ => state_lift_only _ (coins_only _)) state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_other_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.primitive_other_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callbacks_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_callbacks_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_only
