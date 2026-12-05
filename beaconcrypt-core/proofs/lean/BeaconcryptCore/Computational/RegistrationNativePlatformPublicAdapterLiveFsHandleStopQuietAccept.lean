-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietNative
/-! The complete actual Accept controller keeps all malformed, rejected and completed branches. Its driver, replay-aware retention and authentication callbacks are internally certified non-disclosing, with every reached state returned. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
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

/-- Every actual ordinary Server agreement primitive is a quiet backend/provider call or pure refusal. -/
theorem server_kernel_quiet
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((serverKernelH setup checks representation seed selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy NonReveal := by
  rcases query with query | query
  · rcases query with query | query
    · exact primitive_other_quiet setup checks representation seed query state
    · exact kem_quiet setup selected pairs publicKey challenge exposed _ state
  · exact allQueriesSatisfy_pure _ _

/-- Request-journal Get/Put bookkeeping issues no cell disclosure. -/
theorem server_request_quiet (request : RegistrationAgreementExecutor.Request) (state : StateH n source P KemSK) :
    ((serverRequestH request).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact get_quiet
  · intro before
    exact put_quiet _

/-- Every actual ordinary Server driver program is interpreted over its certified primitive leaves. -/
theorem server_old_quiet (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (state : StateH n source P KemSK) :
    ((serverOldH setup checks representation seed selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact server_request_quiet _
  · intro _ before
    exact quiet_simulate_run _ (fun _ => True)
      (fun request _ => server_kernel_quiet setup checks representation seed selected pairs publicKey challenge exposed request)
      _ (all_queries _) before

/-- Both actual root and non-root branches retain per-call observations and their complete persistent state. -/
theorem server_driver_quiet (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((serverDriverH setup checks representation seed selected pairs publicKey challenge exposed index query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl request =>
    apply state_bind_quiet
    · exact observed_lift_quiet _ (server_request_quiet _)
    · intro _ before
      exact root_program_quiet setup.hmac index request before
  | inr request =>
    exact observed_lift_quiet _
      (server_old_quiet setup checks representation seed selected pairs publicKey challenge exposed request) state

/-- All five actual Current side leaves use only pure updates, authentication or platform coins. -/
theorem server_side_quiet (reserve : StateT P ProbComp Bool)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((serverSideH setup reserve query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | view =>
    apply observed_lift_quiet
    intro before
    apply state_bind_quiet
    · exact get_quiet
    · intro _ _
      exact allQueriesSatisfy_pure _ _
  | tick =>
    apply observed_lift_quiet
    intro before
    apply state_bind_quiet
    · exact get_quiet
    · intro current
      exact put_quiet _
  | pin =>
    apply observed_lift_quiet
    intro before
    apply state_bind_quiet
    · exact get_quiet
    · intro _ _
      exact allQueriesSatisfy_pure _ _
  | authenticate pin packet =>
    exact observed_lift_quiet _ (authenticate_quiet setup.source.crypto source.verify pin packet) state
  | reserve => exact observed_lift_quiet _ (platform_quiet reserve) state

/-- The complete actual Current handler composes only the certified driver, retention and side leaves. -/
theorem accept_handler_quiet (reserve : StateT P ProbComp Bool) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((acceptHandlerH setup checks representation seed selected pairs publicKey challenge exposed reserve index query).run state).AllQueriesSatisfy NonReveal := by
  rcases query with query | query
  · rcases query with query | ready
    · exact server_driver_quiet setup checks representation seed selected pairs publicKey challenge exposed index query state
    · exact observed_lift_quiet _ (retain_quiet ready) state
  · exact server_side_quiet setup reserve query state

/-- Every actual typed Accept outcome is quiet without any incoming source invariant. -/
theorem accept_observed_quiet (reserve : StateT P ProbComp Bool) (index : Nat) (packet : registration.InitPacket)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((acceptObservedH setup checks representation seed selected pairs publicKey challenge exposed reserve index packet).run state).AllQueriesSatisfy NonReveal :=
  quiet_simulate_run _ (fun _ => True)
    (fun query _ => accept_handler_quiet setup checks representation seed selected pairs publicKey challenge exposed reserve index query)
    _ (all_queries _) state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_kernel_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_kernel_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_request_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_request_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_old_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_old_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_driver_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_driver_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_side_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_side_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.accept_handler_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.accept_handler_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.accept_observed_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.accept_observed_quiet
