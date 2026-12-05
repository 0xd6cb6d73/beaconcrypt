-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLenses
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietEffects
/-! Actual agreement, authentication and retention leaves do not disclose cell roots or chains. Their original native states, root reports, provider work, hashes and replay-aware retention remain inside the certified returned values. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

/-- Root-reference leaves retain all reports and cache updates while using only quiet root sampling. -/
theorem root_leaf_quiet (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (state : StateH n source P KemSK) :
    ((rootLeafH hmac index request word).run state).AllQueriesSatisfy NonReveal := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word with
    | literal value => simp [rootLeafH, admitted, StateT.run]
    | atom =>
      simp only [rootLeafH, admitted, ↓reduceIte, StateT.run]
      exact allQueriesSatisfy_bind (quiet_map _ _ (root_quiet index _ state.2))
        (fun _ => allQueriesSatisfy_pure _ _)
  · simp [rootLeafH, admitted, StateT.run]

/-- The per-call root driver adds only the original pure observation entry. -/
theorem root_program_quiet (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((rootProgramH hmac index query).run state).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (root_leaf_quiet hmac index _ _ state.2)
    (fun _ => allQueriesSatisfy_pure _ _)

/-- The ordinary Server role backend is its actual ProbComp implementation under source coins. -/
theorem primitive_other_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (seed : PqxdhJointIdentity.IdentitySeed) (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (state : StateH n source P KemSK) :
    ((primitiveOtherH setup checks representation seed query).run state).AllQueriesSatisfy NonReveal := by
  apply finish_native_quiet
  intro state
  apply native_quiet
  intro native
  exact quiet_map _ _ (coins_quiet _)

/-- Authentication forwards only shared World hashing or pure verification. -/
theorem authentication_callbacks_quiet (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (state : StateH n source P KemSK) :
    ((authenticationCallbacksH crypto verify query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | hash request =>
    apply state_bind_quiet
    · intro before
      exact world_quiet _ (effects_quiet _) before
    · intro _ _
      exact allQueriesSatisfy_pure _ _
  | mldsa request => exact allQueriesSatisfy_pure _ _
  | ed25519 request => exact allQueriesSatisfy_pure _ _

/-- The complete actual authentication AST is quiet for every Rust outcome. -/
theorem authenticate_quiet (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (state : StateH n source P KemSK) :
    ((authenticateH crypto verify pin packet).run state).AllQueriesSatisfy NonReveal := by
  apply finish_native_quiet
  intro before
  exact quiet_simulate_run _ (fun _ => True)
    (fun query _ => authentication_callbacks_quiet crypto verify query)
    _ (all_queries _) before

/-- Replay-aware retention runs the actual root-free source store through ordinary coins. -/
theorem retain_quiet (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (state : StateH n source P KemSK) :
    ((retainReferenceH ready).run state).AllQueriesSatisfy NonReveal := by
  apply frontend_lens_quiet
  intro frontend before
  simp only [StateT.run, StateT.lift]
  exact allQueriesSatisfy_bind (coins_quiet _) (fun _ => allQueriesSatisfy_pure _ _)

/-- A StateT lift retains its state and adds no cell effect beyond its actual body. -/
theorem state_lift_quiet {State A : Type} (work : OracleComp CellSpec A)
    (quiet : work.AllQueriesSatisfy NonReveal) (state : State) :
    ((StateT.lift work : StateT State (OracleComp CellSpec) A).run state).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind quiet (fun _ => allQueriesSatisfy_pure _ _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.root_leaf_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.root_leaf_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.root_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.root_program_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.primitive_other_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.primitive_other_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.authentication_callbacks_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.authentication_callbacks_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.authenticate_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.authenticate_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.retain_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.retain_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_lift_quiet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.state_lift_quiet
