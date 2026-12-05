-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualFinish
/-! The receive-ahead session of the honest fixture, with no remaining assumption. `ResidualClaim` (the Server sender pin and associated-data agreement on every supported actual Finish outcome) holds for every shared KEM tag, HMAC and fresh bounds of the control (`residual_claim`). So the Finish-level session facts hold on every supported Finish outcome (`opened_claim_full`), and every supported outcome of the actual fixture run at the fixture Test position carries the receive-ahead session at offset two on its post-Test native state, in both directions (`reached_session_full`). These are the session hypotheses of the receive-ahead native composition; nothing here adds a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession (Session)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach (testPosition OpenedClaim)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened
  (ResidualClaim opened_claim reached_session_residual)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete (finishOutcomes)
variable {n : Nat}

/-- `ResidualClaim` holds on the actual fixture: on every supported actual Finish outcome the World Server's sender is the Server key ID pinned by the installed Beacon shell, and the shell's associated data has the same bytes as the Server peer's metadata. -/
theorem residual_claim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    ResidualClaim (n := n) sharedTag hmac bounds := by
  intro created before after supported
  unfold finishOutcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, prefixCall, following⟩ := supported
  cases prior with
  | none => simp only [mem_support_pure_iff, reduceCtorEq] at following
  | some prior =>
    obtain ⟨created', reached⟩ := prior
    cases replied : reached.1.1.1 with
    | none => simp only [replied, mem_support_pure_iff, reduceCtorEq] at following
    | some response =>
      simp only [replied, mem_support_bind_iff, mem_support_pure_iff] at following
      obtain ⟨finishedAfter, called, same⟩ := following
      cases same
      exact RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualFinish.finish_residual sharedTag hmac bounds
        created before prefixCall response replied after called

/-- The Finish-level session facts (`Opened`) hold on every supported actual Finish outcome, with no remaining assumption. -/
theorem opened_claim_full (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    OpenedClaim (n := n) sharedTag hmac bounds :=
  opened_claim sharedTag hmac bounds (residual_claim sharedTag hmac bounds)

/-- Every supported outcome of the actual fixture run at the fixture Test position carries the receive-ahead session at offset two on its post-Test native state, in both directions, for every shared KEM tag, HMAC and fresh bounds, with no remaining assumption. -/
theorem reached_session_full (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) :
    ∀ outcome ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.outcomes (n := n) sharedTag hmac bounds
      direction (testPosition direction)),
      ∃ created before after warmed result, outcome = some (created, before, after, warmed, result) ∧
        Session hmac direction 2 result.1.2 :=
  reached_session_residual sharedTag hmac bounds direction (residual_claim sharedTag hmac bounds)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.residual_claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.residual_claim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.opened_claim_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.opened_claim_full

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.reached_session_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidual.reached_session_full
