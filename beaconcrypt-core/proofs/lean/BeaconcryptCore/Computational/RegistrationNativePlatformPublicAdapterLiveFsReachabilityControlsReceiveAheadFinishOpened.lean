-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishPeer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishBeacon
/-! The Finish-level facts of the receive-ahead session on the actual fixture, with the structural part discharged. On every supported actual Finish outcome the Server peer `1` and the Beacon owner `0` both hold structurally valid kernels with empty skipped-key caches (`finish_peer`, `finish_beacon`). What remains of `Opened` is `Residual`: the Server's sender ID equals the Server key ID pinned by the installed Beacon shell, and the installed Beacon shell's associated data has the same bytes as the Server peer's metadata. Given `Residual` on every supported Finish outcome, `OpenedClaim` holds, and so every supported post-Test state of the fixture run carries the session at offset two. These hold for every shared KEM tag, HMAC and fresh bounds of the control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishSession (Session Opened)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishReach (testPosition OpenedClaim reached_session)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete (finishOutcomes)
private abbrev control := RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat}

/-- The Finish-level facts not yet derived from the actual source: the Server sender pin and associated-data agreement of the installed session. -/
def Residual (state : Native n) : Prop :=
  ∃ server peer owner shell kernel,
    state.server.world.world.1.server = some server ∧ server.records.server.peers 1#u64 = some peer ∧
    state.beacons[0]? = some owner ∧
    state.server.world.world.1.owners[owner.worldOwner]? = some (.established shell kernel) ∧
    server.sender = shell.control.server_binding.identity_key_id ∧
    PqxdhRefinement.absBytes shell.associatedData = PqxdhRefinement.absBytes peer.metadata

/-- `Residual` on every supported actual Finish outcome of the fixture. -/
def ResidualClaim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) : Prop :=
  ∀ created before after, some (created, before, after) ∈ support (finishOutcomes (n := n) sharedTag hmac bounds) →
    Residual after.1.2

private theorem established_inj {shell shell' : PqxdhRecordLiftInterface.BeaconShell}
    {kernel kernel' : ratchet.concrete.ConcreteRatchetKernel}
    (same : PqxdhRecordLiftBeacon.Phase.established shell kernel = .established shell' kernel') :
    shell = shell' ∧ kernel = kernel' := by
  injection same with left right
  exact ⟨left, right⟩

/-- The structural Finish facts are proved; only `Residual` is needed for `OpenedClaim`. -/
theorem opened_claim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (residual : ResidualClaim (n := n) sharedTag hmac bounds) : OpenedClaim (n := n) sharedTag hmac bounds := by
  intro created before after supported
  obtain ⟨server, peer, owner, shell, kernel, serverAt, peerAt, ownerAt, kernelAt, pinned, associated⟩ :=
    residual created before after supported
  have finished := supported
  unfold finishOutcomes at finished
  simp only [mem_support_bind_iff] at finished
  obtain ⟨prior, prefixCall, following⟩ := finished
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
      obtain ⟨server', peer', serverAt', peerAt', peerValid, peerEmpty⟩ :=
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishPeer.finish_peer sharedTag hmac bounds
          created before prefixCall response replied after called
      obtain ⟨owner', shell', kernel', _capability, ownerAt', kernelAt', beaconValid, beaconEmpty, _, _⟩ :=
        RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishBeacon.finish_beacon sharedTag hmac bounds
          created before prefixCall response replied after called
      have serverEq : server' = server := Option.some.inj (serverAt'.symm.trans serverAt)
      subst serverEq
      have peerEq : peer' = peer := Option.some.inj (peerAt'.symm.trans peerAt)
      subst peerEq
      have ownerEq : owner' = owner := Option.some.inj (ownerAt'.symm.trans ownerAt)
      subst ownerEq
      obtain ⟨shellEq, kernelEq⟩ := established_inj (Option.some.inj (kernelAt'.symm.trans kernelAt))
      subst shellEq
      subst kernelEq
      exact ⟨server', peer', owner', shell', kernel', serverAt, peerAt, ownerAt, kernelAt, peerValid, peerEmpty,
        beaconValid, beaconEmpty, pinned, associated⟩

/-- Given `Residual` on every supported Finish outcome, every supported outcome of the actual fixture run at the fixture position carries the session at offset two on its post-Test native state. -/
theorem reached_session_residual (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (residual : ResidualClaim (n := n) sharedTag hmac bounds) :
    ∀ outcome ∈ support (RegistrationNativePlatformPublicAdapterRecordReachabilityTestReach.outcomes (n := n) sharedTag hmac bounds
      direction (testPosition direction)),
      ∃ created before after warmed result, outcome = some (created, before, after, warmed, result) ∧
        Session hmac direction 2 result.1.2 :=
  reached_session sharedTag hmac bounds direction (opened_claim sharedTag hmac bounds residual)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.Residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.Residual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.ResidualClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.ResidualClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.opened_claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.opened_claim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.reached_session_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsReceiveAheadFinishOpened.reached_session_residual
