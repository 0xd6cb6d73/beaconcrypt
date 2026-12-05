-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut
/-! The literal successful active Beacon controller retains the exact mandatory pinned ML authentication and same reached first-record initializer through the complete terminal/install suffix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationActive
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


/-- A successful actual active Finish derives its same first-record binding and real ML verification internally; the terminal suffix keeps the exact Stage and actual lifecycle. -/
theorem active (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (index : Nat) (owner : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : registration.ResponsePacket) (past later : List Stage)
    (owners nextOwners : RegistrationNativeBeaconFrontend.State source)
    (environment nextEnvironment : EnvState RegistrationServerRoleBackend.State)
    (before after : S × Trace (S := S)) (application : Pqxdh.Bytes)
    (supported : ((((.ok (some application), later), nextOwners), nextEnvironment), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation)
        ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active
          (n := n) (E := E) setup wire id index owner pending oneTime (.Some packet)).run past).run owners).run environment)).run before)) :
    ∃ (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon)
      (request : registration.MldsaVerificationRequest),
      registration.begin_beacon_completion agreed = .ok initial ∧ initial.agreement = agreed ∧
      initial.agreement.binding.server_pin = pending.binding.server_pin ∧
      request.public_key = initial.agreement.binding.server_pin.public_key ∧
      request.signature = packet.signature ∧ request.context = authentication.SIGNING_CONTEXT ∧
      RegistrationAuthenticationShared.verifyMldsa source.verify request = true ∧
      later = past ++ [.beaconFirstRecord initial (.ok (.Ok completed))] := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.factorization,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨⟨reply, middleEnvironment, middleTape⟩, middle⟩, called, suffix⟩ := supported
  obtain ⟨completed, replyEq⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalSuccess.terminal
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) index owner reply middleTape
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.abortedOwners index pending owners)
        middleEnvironment middle ((((.ok (some application), later), nextOwners), nextEnvironment), after) application suffix rfl
  rw [replyEq] at called suffix
  obtain ⟨agreed, initial, request, began, literal, binding, key, signature, context, verified, tape⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthorityCut.body_some_run setup wire id implementation owner oneTime
      pending packet completed environment middleEnvironment past middleTape before middle called
  have suffixTape := suffix
  unfold RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal at suffixTape
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconTerminalPure.old_nested,
    simulateQ_map, StateT.run_map, support_map] at suffixTape
  obtain ⟨actual, _terminalCalled, same⟩ := suffixTape
  have tapeEq : middleTape = later := congrArg (fun result => result.1.1.1.2) same
  exact ⟨agreed, initial, completed, request, began, literal, binding, key, signature, context, verified,
    tapeEq.symm.trans tape⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationActive


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationActive.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAuthenticationActive.active
