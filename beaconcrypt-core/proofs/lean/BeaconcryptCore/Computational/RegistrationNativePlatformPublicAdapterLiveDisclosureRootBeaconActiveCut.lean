-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactorCut
/-! The actual active Beacon controller exposes its complete mandatory-authentication factor before the real terminal installation. Original root witnesses remain associated with the same collector occurrence through every suffix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut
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

def abortedOwners (index : Nat) (pending : registration.BeaconPending) (owners : RegistrationNativeBeaconFrontend.State source) :
    RegistrationNativeBeaconFrontend.State source := match owners[index]? with
  | none => owners
  | some current => owners.set index {current with phase := .aborted (RegistrationResponse.abortedState pending)}

/-- The literal active source controller is its observed factor followed by the actual terminal on the actual locally updated owner table; every root leaf and environment state remains in the same tree. -/
theorem factorization (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (packet : core.option.Option registration.ResponsePacket) (past : List Stage)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvState Auxiliary) :
    ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.active
      (n := n) (E := E) setup wire id index owner pending oneTime packet).run past).run owners).run environment) =
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconFactor.body
        (n := n) (E := E) setup wire id pending packet owner oneTime).run (environment, past) >>= fun result =>
          ((((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.terminal
            (n := n) (E := E) index owner result.1).run result.2.2).run (abortedOwners index pending owners)).run result.2.1)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.delayed_phase]
  simp only [StateT.run_bind]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.lift,
    StateT.run, bind_map_left]
  apply bind_congr
  rintro ⟨reply, nextEnvironment, later⟩
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconLoggedFactor.old,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld,
    RegistrationNativeBeaconFrontend.updatePhase, StateT.lift, StateT.run,
    StateT.monad_bind_def, StateT.bind, StateT.monad_pure_def, StateT.pure,
    modify_apply, pure_apply, simulateQ_pure, pure_bind, map_pure, bind_pure_comp,
    abortedOwners]
  rfl

/-- Every actual suffix preserves an earlier root witness and its exact callback occurrence, without adding any local ghost state to its original backend. -/
theorem retained (implementation : QueryImpl (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (agreed : agreement.BeaconAgreement) (work : OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (before after : S × Trace (S := S)) (reply : A)
    (prior : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed before.2)
    (supported : (reply, after) ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler implementation) work).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness implementation agreed after.2 := by
  have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.program_prefix implementation work before (reply, after) supported
  have scopedRun := RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope.program implementation work before (reply, after) supported
  obtain ⟨root, present, pending, requested, replied, resumed, cleared, ordinal, command, opening, reached⟩ := prior
  exact ⟨root, RegistrationNativePlatformPublicAdapterLiveDisclosureRootRetention.retained kept root present,
    pending, requested, replied, resumed, cleared, ordinal.trans scopedRun.position.symm,
    command.trans scopedRun.active.symm, opening.trans scopedRun.opening.symm, reached⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.factorization

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconActiveCut.retained
