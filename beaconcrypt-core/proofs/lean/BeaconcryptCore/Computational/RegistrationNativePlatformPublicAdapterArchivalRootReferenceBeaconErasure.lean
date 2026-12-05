-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient
/-! Forgetting only the private reference-root map gives the literal candidate-free source Beacon agreement and first-record continuation. The equality preserves owner state, the complete environment, all actual requests and all optional or failing replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient (logged)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}

/-- Lifting the actual agreement through owner state leaves every owner literal and retains the complete actual mutable environment. -/
theorem logged_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (logged (n := n) (E := E) setup owner oneTime) work).run owners).run environment =
      (fun result => ((result.1, owners), result.2)) <$>
        ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime) work).run environment) := by
  induction work using OracleComp.inductionOn generalizing environment with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logged, StateT.run_lift,
      bind_pure_comp, map_bind, bind_map_left, ih]

/-- The tracked service executes the complete actual agreement and post-agreement opening/installation after its private root table is erased. -/
theorem tracked (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (roots : Roots) :
    Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.tracked
      (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime authenticated).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication setup wire index owner oneTime authenticated := by
  have erased := congrArg (simulateQ (logged (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.program
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated) roots)
  rw [simulateQ_map] at erased
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.tracked,
    StateT.run, map_bind, Functor.map_map, id_map']
  simp only [StateT.run] at erased
  trans (do
    let agreed ← simulateQ (logged (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)
    RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed)
  · rw [← erased, bind_map_left]
  · funext owners environment
    change (((simulateQ (logged (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated) >>= fun agreed =>
        RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed).run owners).run environment) = _
    simp only [StateT.run_bind, logged_program, bind_map_left]
    rfl

/-- The root-reference client has the literal whole actual source post-authentication computation, including all refusal and failure paths, with no caller source equation. -/
theorem client (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (roots : Roots) :
    Prod.fst <$> (simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.source
        (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)).run roots =
      RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication setup wire index owner oneTime authenticated := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client_source, tracked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.logged_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.logged_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconErasure.client
