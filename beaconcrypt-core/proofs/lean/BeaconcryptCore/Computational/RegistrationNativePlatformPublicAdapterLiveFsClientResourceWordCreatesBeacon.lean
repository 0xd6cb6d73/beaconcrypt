-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds
/-! Complete Beacon Finish emits no private KEM-pool creation. The source proof keeps owner-specific primitive calls, mutable request history, actual opening/install/abort and native get/commit paths. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon
open RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates (Creates)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
private theorem simulate_zero {J : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp WordSpec))
    (zero : ∀ query, (implementation query).IsQueryBoundP (Creates (KemSK := KemSK)) 0) (work : OracleComp oracle Value) :
    (simulateQ implementation work).IsQueryBoundP (Creates (KemSK := KemSK)) 0 :=
  (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim) (fun query _ => zero query)
private def KernelCreate : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain → Prop
  | .inl (.inr (.inl .create)) => True
  | _ => False
private instance : DecidablePred (KernelCreate (KemSK := KemSK)) := fun query => by
  unfold KernelCreate
  split <;> infer_instance
private theorem primitive_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).IsQueryBoundP
      (Creates (KemSK := KemSK)) (if KernelCreate query then 1 else 0) := by
  rcases query with (other | kem) | root
  · apply simulate_zero
    exact fun query => by simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins,
      Creates, isQueryBoundP_query_iff]
  · rcases kem with pool | key
    · cases pool <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        Creates, KernelCreate, isQueryBoundP_query_iff]
    · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
        Creates, KernelCreate, isQueryBoundP_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel,
      Creates, KernelCreate, isQueryBoundP_query_iff]
private theorem primitive_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value)
    (cap : Nat) (bounded : work.IsQueryBoundP (KernelCreate (KemSK := KemSK)) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime) work).IsQueryBoundP
      (Creates (KemSK := KemSK)) cap :=
  bounded.simulateQ_of_step
    (fun query marked => by simpa only [marked, ite_true] using primitive_bound (n := n) (E := E) setup owner oneTime query)
    (fun query unmarked => by simpa only [unmarked, ite_false] using primitive_bound (n := n) (E := E) setup owner oneTime query)

private theorem beacon_kernel_zero (handle : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some handle) selected).IsQueryBoundP
      (KernelCreate (KemSK := KemSK)) 0 := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, KernelCreate,
    isQueryBoundP_query_iff, isQueryBoundP_pure]
  rename_i ciphertext
  cases ciphertext <;> simp [KernelCreate, isQueryBoundP_map_iff, isQueryBoundP_query_iff]

private theorem agreement_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime selected).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  exact (isQueryBoundP_map_iff _ _ 0).2
    (primitive_program setup owner oneTime _ 0 (beacon_kernel_zero owner.kemHandle selected))

private theorem agreement_program_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 :=
  (isQueryBoundP_false work 0).simulateQ_run_of_step
    (fun _ impossible _ => impossible.elim)
    (fun query _ state => agreement_zero (n := n) (E := E) setup owner oneTime query state) environment

private theorem world_zero (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  apply simulate_zero
  exact fun query => by simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld,
    Creates, isQueryBoundP_query_iff]

private theorem afterAuthentication_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) setup wire index owner oneTime authenticated).run owners).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  change (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2).IsQueryBoundP _ 0
  apply isQueryBoundP_bind (n := 0) (m := 0) (agreement_program_zero setup owner oneTime _ environment)
  exact fun agreed _ => world_zero _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _) owners agreed.2

private theorem choice_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) setup wire index owner oneTime reply).run owners).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  cases reply with
  | fail error | div => exact world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | ok result =>
    cases result with
    | Err previous => cases previous with
      | Rejected _ => exact world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment
      | Aborted _ => exact world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
    | Ok authenticated => exact afterAuthentication_zero setup wire index owner oneTime authenticated owners environment

private theorem active_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) setup wire index owner oneTime pending aborted packet).run owners).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active, StateT.run_bind]
  apply isQueryBoundP_bind (n := 0) (m := 0) (world_zero _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment)
  exact fun checked _ => choice_zero setup wire index owner oneTime checked.1.1 checked.1.2 checked.2

private theorem finish_body_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) setup wire index packet).run owners).run environment).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish, StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => trivial
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins scalar | established completed | aborted control =>
      simpa only [phase, StateT.run_pure] using (isQueryBoundP_pure _ _ 0)
    | initSent pending oneTime =>
      simp only [phase]
      cases abortedEq : pending.aborted_state with
      | fail error | div => trivial
      | ok control => exact active_zero setup wire index owner oneTime pending control packet owners environment

private theorem ambient_zero
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (KemSK := KemSK)) work).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 :=
  simulate_zero _ (fun query => by simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
    Creates, isQueryBoundP_query_iff]) work

/-- The complete actual Beacon Finish wrapper never creates a private KEM-pool entry. -/
theorem finish_zero (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish (n := n) (source := source) (E := E) setup wire index packet).IsQueryBoundP
      (Creates (KemSK := KemSK)) 0 := by
  change (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)).IsQueryBoundP _ 0
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, Creates, isQueryBoundP_query_iff]
  · exact fun opened _ => isQueryBoundP_bind
      (finish_body_zero setup wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
      (fun _ _ => ambient_zero _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_zero includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.finish_body_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.active_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.choice_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.agreement_program_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.beacon_kernel_zero,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreatesBeacon.world_zero]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
  BeaconcryptCore.Computational.RegistrationWorldAgreement.recorded]
