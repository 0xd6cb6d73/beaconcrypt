-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! The actual Beacon post-authentication agreement has a reference-only completion interface. The executable client retains public completion fields and an opaque root reference; only its private source service restores the root before the literal first-record/open/install continuation. Every refusal, abort, failure and mutable source effect remains present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Beacon)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Outcome observe)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}
abbrev WordM := RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.WordM
  (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
abbrev PostSpec := RustM (Option Beacon) →ₒ RustM (Option Pqxdh.Bytes)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec + PostSpec

def driverLift : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (OracleComp Spec) :=
  fun query => (Spec.query (.inl query) : OracleComp Spec _)

def completion : RustM Outcome → RustM (Option Beacon)
  | .fail error => .fail error
  | .div => .div
  | .ok (.completed _ (.beacon ready)) => .ok (some ready)
  | .ok _ => .ok none

def restore (roots : Roots) : RustM (Option Beacon) → RustM agreement.AgreementEffect
  | .fail error => .fail error
  | .div => .div
  | .ok none => .ok (.Rejected .None)
  | .ok (some ready) => .ok (.BeaconComplete
      ⟨ready.candidate, ready.binding, ⟨roots ready.reference⟩, ready.applicationCiphertext⟩)

noncomputable def post (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (roots : Roots) (ready : RustM (Option Beacon)) :
    WordM (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) (RustM (Option Pqxdh.Bytes)) :=
  RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner (restore roots ready))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _)

noncomputable def logged (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec
      (WordM (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) :=
  fun query => StateT.lift (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime query)

noncomputable def source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Spec (StateT Roots (WordM (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)))
  | .inl query => (logged setup owner oneTime).mapStateTBase RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source query
  | .inr ready => fun roots => (fun reply => (reply, roots)) <$> post setup wire index owner roots ready

def finish (result : RustM Outcome) : OracleComp Spec (RustM (Option Pqxdh.Bytes)) :=
  (Spec.query (.inr (completion result)) : OracleComp Spec _)

/-- Fresh source admission discharges the only impossible native-completion case; the remaining literal first-record and abort continuations agree on every result. -/
theorem post_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (result : RustM Outcome)
    (safe : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.Safe result) (roots : Roots) :
    post (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner roots (completion result) =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner (observe roots result) := by
  cases result with
  | fail error => rfl
  | div => rfl
  | ok outcome =>
    cases outcome with
    | completed word ready => cases ready <;> rfl
    | native frame =>
      rcases frame with ⟨phase, word⟩
      cases phase
      case BeaconComplete accepted => exact (safe accepted rfl).elim
      all_goals rfl

/-- The reference-only completion callback runs the entire actual source opening/installation or abort and leaves the private root table unchanged. -/
theorem finish_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes) (result : RustM Outcome)
    (safe : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.Safe result) (roots : Roots) :
    (simulateQ (source (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime) (finish result)).run roots =
      (fun reply => (reply, roots)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner (observe roots result) := by
  simp only [finish, simulateQ_spec_query, source, StateT.run]
  rw [post_source setup wire index owner result safe roots]
  rfl

/-- Driver queries preserve all actual owner-specific classical inputs, request journals and source effects while the root table stays private. -/
theorem driver_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) (roots : Roots) :
    (simulateQ (source (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime) (simulateQ driverLift work)).run roots =
      simulateQ (logged setup owner oneTime)
        ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run roots) := by
  rw [← QueryImpl.simulateQ_compose, QueryImpl.simulateQ_mapStateTBase_run]
  have same : (source (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime ∘ₛ driverLift) =
      (logged setup owner oneTime).mapStateTBase RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source := by
    funext query previous
    simp only [QueryImpl.compose, driverLift, simulateQ_spec_query, source]
  rw [same]

def client (authenticated : registration.AuthenticatedResponse) : OracleComp Spec (RustM (Option Pqxdh.Bytes)) := do
  let result ← simulateQ driverLift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
  finish result

noncomputable def tracked (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) :
    StateT Roots (WordM (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)) (RustM (Option Pqxdh.Bytes)) := fun roots => do
  let result ← simulateQ (logged setup owner oneTime)
    ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run roots)
  (fun reply => (reply, result.2)) <$>
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner result.1

private theorem simulation_support {J A : Type} {spec : OracleSpec J} {m : Type → Type}
    [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    (implementation : QueryImpl spec m) (work : OracleComp spec A) (value : A)
    (supported : value ∈ MonadAttach.support (simulateQ implementation work)) : value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure reply =>
    simp only [simulateQ_pure] at supported
    have same := LawfulMonadAttach.eq_of_canReturn_pure supported
    cases same
    simp only [mem_support_pure_iff]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at supported
    obtain ⟨reply, _called, continued⟩ := LawfulMonadAttach.canReturn_bind_imp' supported
    rw [mem_support_bind_iff]
    exact ⟨reply, mem_support_query query reply, ih reply continued⟩

/-- Literal actual fresh Beacon admission and its complete first-record/installation continuation have the reference-only executable client, jointly preserving the private source state. No whole-run or successful-completion equation is assumed. -/
theorem client_source (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (roots : Roots) :
    (simulateQ (source (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime)
      (client authenticated)).run roots =
      (tracked (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime authenticated).run roots := by
  have joint := congrArg (simulateQ (logged (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon_source authenticated roots)
  rw [simulateQ_map] at joint
  unfold client
  rw [simulateQ_bind, StateT.run_bind, driver_source]
  unfold tracked
  simp only [StateT.run] at joint ⊢
  rw [← joint, bind_map_left]
  apply MonadAttach.bind_congr_of_forall_mem_support
  intro result supported
  have mapped := QueryImpl.simulateQ_mapStateTBase_run
    (logged (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated) roots
  simp only [StateT.run] at mapped
  rw [mapped] at supported
  have seen : result.1 ∈ MonadAttach.support (simulateQ
      ((logged (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime).mapStateTBase
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)) :=
    ⟨roots, result.2, supported⟩
  have reachable := simulation_support _ _ result.1 seen
  have safe := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconShape.beacon_safe authenticated result.1 reachable
  simpa only [StateT.run] using finish_source (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime result.1 safe result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.post_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driver_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client_source
