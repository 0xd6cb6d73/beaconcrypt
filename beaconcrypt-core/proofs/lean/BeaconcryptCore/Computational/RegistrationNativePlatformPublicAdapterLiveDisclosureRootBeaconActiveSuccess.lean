-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut
/-! A successful actual active Beacon controller derives its original private root occurrence and exact first-record Stage internally, while retaining the original collector backend through the actual terminal suffix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveSuccess
open BeaconcryptCore.Refinement
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary A S : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev RootSpec := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Trace := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace S
local notation "Stage" => RegistrationNativePlatformPublicAdapterSourceTrace.Stage

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before
private theorem pure_apply {T X : Type} {m : Type → Type} [Monad m] (value : X) (before : T) :
    (pure value : StateT T m X) before = pure (value, before) := rfl
private theorem modify_apply {T : Type} {m : Type → Type} [Monad m] (function : T → T) (before : T) :
    (modify function : StateT T m Unit) before = pure ((), function before) := rfl


/-- Successful actual active Finish derives its original root occurrence before terminal installation, then retains that occurrence with the exact first-record descriptor through the complete suffix. -/
theorem active (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (index : Nat) (owner : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : core.option.Option registration.ResponsePacket) (past later : List Stage)
    (owners nextOwners : RegistrationNativeBeaconFrontend.State source)
    (environment nextEnvironment : EnvState RegistrationServerRoleBackend.State)
    (before after : S × Trace (S := S)) (application : Pqxdh.Bytes)
    (supported : ((((.ok (some application), later), nextOwners), nextEnvironment), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active
          (n := n) (E := E) setup wire id index owner pending oneTime packet).run past).run owners).run environment)).run before)) :
    ∃ (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon),
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed after.2 ∧
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      later = past ++ [.beaconFirstRecord initial (.ok (.Ok completed))] := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.factorization,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨reply, middleEnvironment, middleTape⟩, middle⟩, called, suffix⟩ := supported
  obtain ⟨completed, replyEq⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess.terminal
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) index owner reply middleTape
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.abortedOwners index pending owners)
        middleEnvironment middle ((((.ok (some application), later), nextOwners), nextEnvironment), after) application suffix rfl
  rw [replyEq] at called suffix
  obtain ⟨agreed, initial, witnessed, began, tape⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut.body_run setup wire id implementation owner oneTime
      pending packet completed environment middleEnvironment past middleTape before middle called
  have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.retained implementation agreed
    ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
      (n := n) (E := E) index owner (.ok (.finished (some completed)))).run middleTape).run
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.abortedOwners index pending owners)).run middleEnvironment)
      middle after (((.ok (some application), later), nextOwners), nextEnvironment) witnessed suffix
  have suffixTape := suffix
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal at suffixTape
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.old_nested,
    simulateQ_map, StateT.run_map, support_map] at suffixTape
  obtain ⟨actual, _terminalCalled, same⟩ := suffixTape
  have tapeEq : middleTape = later := congrArg (fun result => result.1.1.1.2) same
  exact ⟨agreed, initial, completed, kept, began,
    (RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.pending agreed initial began).1,
      tapeEq.symm.trans tape⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveSuccess

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveSuccess.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveSuccess.active
