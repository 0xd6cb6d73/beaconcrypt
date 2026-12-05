-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinishAgreement

/-! The literal Finish client composes actual preparation, saved-owner agreement and its one first-opening/post suffix. The original fresh reached-state merge and observation return add no query and retain all stateful outcomes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem finish_delegate_class (kind : QueryClass) (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (openingCost kind) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client, simulateQ_bind]
  rw [← Nat.zero_add (openingCost kind)]
  apply triple_bind_class_bound (servicePredicate kind) _ _ 0 (openingCost kind)
  · intro current localEnv actual
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    have routed :
        (Component.BeaconFinish.finishHandler (n := n) (P := P) setup selected pairs publicKey challenge exposed rootIndex index packet ∘ₛ
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime ∘ₛ
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift) =
        Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex := by
      funext query
      change simulateQ
        (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet ∘ₛ
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
        (liftM (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec.query (.inl query))) = _
      rw [simulateQ_spec_query]
      exact simulateQ_spec_query
        (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
        (.inr (owner, oneTime, .inl query))

    rw [routed]
    exact finish_driver_program_class setup selected pairs publicKey challenge exposed owner oneTime kind rootIndex
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) current localEnv actual
  · intro result current localEnv actual
    have delegated :
        simulateQ (Component.BeaconFinish.finishHandler (n := n) (P := P) setup selected pairs publicKey challenge exposed rootIndex index packet)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime
            (.inr (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result))) =
        Component.BeaconFinish.post setup.source index owner
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result) :=
      simulateQ_spec_query
        (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
        (.inr (owner, oneTime, .inr
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result)))
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish,
      simulateQ_spec_query]
    rw [delegated]
    exact finish_post_class kind setup.source index owner
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion result) current localEnv actual

/-- The complete literal client keeps every preparation/driver/post outcome and all full local states at four hashes, one raw opening and no seal. -/
theorem finish_body_class (kind : QueryClass) (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((((Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 4 | .seal => 0 | .raw => 1) := by
  unfold Component.BeaconFinish.body RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
  simp only [simulateQ_bind, simulateQ_spec_query, Component.BeaconFinish.finishHandler]
  let next : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared source →
      Component.InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes)) := fun prepared =>
    simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
      (match prepared with
      | .finished reply => pure reply
      | .authenticated owner oneTime authenticated =>
        simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner oneTime)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))
  have continued : ∀ prepared current localEnv actual,
      ((((next prepared).run current).run localEnv).run actual).IsQueryBoundP
        (servicePredicate kind) (openingCost kind) := by
    intro prepared current localEnv actual
    cases prepared with
    | finished reply =>
      simp only [next, simulateQ_pure, StateT.run_pure]
      exact isQueryBoundP_pure _ _ _
    | authenticated owner oneTime authenticated =>
      exact finish_delegate_class setup selected pairs publicKey challenge exposed kind rootIndex index packet
        owner oneTime authenticated current localEnv actual
  have result := triple_bind_class_bound (servicePredicate kind)
    (Component.BeaconFinish.prepare (n := n) (P := P) setup index packet) next
    (match kind with | .hash => 3 | _ => 0) (openingCost kind)
    (fun current localEnv actual => by
      cases kind <;> exact finish_prepare_class _ setup index packet current localEnv actual)
    continued owners environment before
  cases kind <;> exact result

/-- Original observed Finish merges the returned locals over the actual reached Word; no incoming state snapshot replaces that poststate. -/
theorem finish_observed_class (kind : QueryClass) (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.BeaconFinish.observed setup selected pairs publicKey challenge exposed rootIndex index packet).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 4 | .seal => 0 | .raw => 1) := by
  rw [Component.BeaconFinish.observed_run]
  simpa only [isQueryBoundP_map_iff] using
    finish_body_class setup selected pairs publicKey challenge exposed kind rootIndex index packet _ _ _

/-- Actual per-call Finish resets only its observations and returns those actual ordered observations with the full reached Word. -/
theorem finish_class (kind : QueryClass) (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (before : State n source P KemSK) :
    ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before).IsQueryBoundP
      (servicePredicate kind) (match kind with | .hash => 4 | .seal => 0 | .raw => 1) := by
  rw [Component.BeaconFinish.finish_run]
  simpa only [isQueryBoundP_map_iff] using
    finish_observed_class setup selected pairs publicKey challenge exposed kind rootIndex index packet ([], before)

/-- Finish submits no selected encryption plaintext, including all original malformed and refused paths. -/
theorem finish_fits (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (maximum : Nat) (before : State n source P KemSK) :
    ((Component.BeaconFinish.finish setup selected pairs publicKey challenge exposed rootIndex index packet).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ maximum) :=
  no_seals_plaintext_fits _ maximum
    (finish_class setup selected pairs publicKey challenge exposed .seal rootIndex index packet before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_body_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_body_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_body_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_prepare_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_driver_program_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_post_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_body_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.no_seals_plaintext_fits]
