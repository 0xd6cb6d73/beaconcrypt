-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoinsNative
/-! The actual Accept controller is coin-only through its original agreement driver, request journal, authentication, reservation and replay-aware retention. This certificate retains every parsed, rejected, failed and completed result and the full reached native/provider/root/observation state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhKemIndCca
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Every actual ordinary agreement leaf is its source backend/provider or the intercepted pure root refusal. -/
theorem server_kernel_only
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((serverKernelH setup checks representation seed selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .inl (.inl request) => primitive_other_only setup checks representation seed request state
    | .inl (.inr request) => kem_only setup selected pairs publicKey challenge exposed (.inr request) state
    | .inr _ => allQueriesSatisfy_pure _ _

/-- Actual request bookkeeping performs its original masked Get and journal-appending Put. -/
theorem server_request_only (request : RegistrationAgreementExecutor.Request) (state : StateH n source P KemSK) :
    ((serverRequestH request).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _ get_only (fun _ => put_only _) state

/-- The unchanged ordinary driver AST follows its actual prior journal update and certified primitive leaves. -/
theorem server_old_only (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (state : StateH n source P KemSK) :
    ((serverOldH setup checks representation seed selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _ (server_request_only _)
    (fun _ => onlyCoins_simulate_run _
      (server_kernel_only setup checks representation seed selected pairs publicKey challenge exposed) _) state

/-- Root and ordinary branches preserve their complete per-call observation and persistent states. -/
theorem server_driver_only (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .inl request => state_bind_only _ _ (observed_lift_only _ (server_request_only _))
        (fun _ => root_program_only setup.hmac index request) state
    | .inr request => observed_lift_only _
        (server_old_only setup checks representation seed selected pairs publicKey challenge exposed request) state

/-- All five actual Current side callbacks retain their original fields, authentication and reservation effects. -/
theorem server_side_only (reserve : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((serverSideH setup reserve query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .view => observed_lift_only _ (state_bind_only _ _ get_only (fun _ _ => allQueriesSatisfy_pure _ _)) state
    | .tick => observed_lift_only _ (state_bind_only _ _ get_only (fun _ => put_only _)) state
    | .pin => observed_lift_only _ (state_bind_only _ _ get_only (fun _ _ => allQueriesSatisfy_pure _ _)) state
    | .authenticate pin packet => observed_lift_only _ (authenticate_only setup.source.crypto source.verify pin packet) state
    | .reserve => observed_lift_only _ (platform_only reserve) state

/-- The complete actual Current handler internally closes its driver, retention and side callbacks. -/
theorem accept_handler_only (reserve : StateT P ProbComp Bool) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index query).run state).AllQueriesSatisfy OnlyCoins := by
  exact match query with
    | .inl (.inl request) => server_driver_only setup checks representation seed selected pairs publicKey challenge exposed index request state
    | .inl (.inr ready) => observed_lift_only _ (retain_only ready) state
    | .inr request => server_side_only setup reserve request state

/-- Every original typed Accept path is certified without an incoming source or success condition. -/
theorem accept_observed_only (reserve : StateT P ProbComp Bool) (index : Nat) (packet : registration.InitPacket)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_simulate_run _
    (accept_handler_only setup checks representation seed selected pairs publicKey challenge exposed reserve index) _ state

/-- Actual Accept returns its complete reply, root observations and reached state using only source coins. -/
theorem accept_only (reserve : StateT P ProbComp Bool) (index : Nat) (packet : registration.InitPacket)
    (state : StateH n source P KemSK) :
    ((acceptH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run state).AllQueriesSatisfy OnlyCoins :=
  observed_run_only _
    (accept_observed_only setup checks representation seed selected pairs publicKey challenge exposed reserve index packet) state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_observed_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_observed_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_only
