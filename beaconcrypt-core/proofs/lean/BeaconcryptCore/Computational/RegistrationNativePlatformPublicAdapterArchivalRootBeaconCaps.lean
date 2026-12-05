-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps
/-! Root-aware Beacon controllers preserve all-reply private creation/reveal limits. Reifying honest roots cannot create a KEM capability or reveal a KEM secret, even when root replies alter subsequent installation success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalRootCapabilities (predicate old_bound get_zero modify_zero)
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

abbrev M (Value : Type) := RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M
  (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value

def Bounded (kind : Kind) (cap : Nat)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).IsQueryBoundP (predicate (KemSK := KemSK) kind) cap

private theorem pure_bound (kind : Kind) (cap : Nat) (value : Value) :
    Bounded kind cap (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) := by
  intro owners environment
  simp only [StateT.run_pure, isQueryBoundP_pure]

private theorem bind_bound (kind : Kind) (left right : Nat)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next)
    (first : Bounded kind left work) (later : ∀ value, Bounded kind right (next value)) :
    Bounded kind (left + right) (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact isQueryBoundP_bind (first owners environment) (fun middle _ => later middle.1.1 middle.1.2 middle.2)

private theorem bind_zero (kind : Kind)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next)
    (first : Bounded kind 0 work) (later : ∀ value, Bounded kind 0 (next value)) :
    Bounded kind 0 (work >>= next) := bind_bound kind 0 0 work next first later

/-- Lifting any original actual Beacon source continuation preserves its private capability bill on every owner/environment state. -/
theorem liftOld_bound (kind : Kind)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value) (cap : Nat)
    (bounded : RegistrationNativeKemBeaconFootprint.Bounded kind cap work) :
    Bounded kind cap (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work) := by
  intro owners environment
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld StateT.run
  apply old_bound kind _ cap
  apply RawCtxSourceOpen.simulate_bound _ (RegistrationNativeKemBeaconFootprint.counted kind) _ _ cap (bounded owners environment)
  intro query
  rcases query with query | (query | (query | key))
  · simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemBeaconFootprint.counted,
      RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      RegistrationNativeKemBeaconFootprint.counted, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · cases query <;> cases kind <;> simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      RegistrationNativeKemBeaconFootprint.counted, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · simp [RegistrationNativeKemBeaconCompiler.trusted, RegistrationNativeKemServerInterface.lift,
      RegistrationNativeKemBeaconFootprint.counted, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]

private theorem simulate_zero {J : Type} (spec : OracleSpec J) (kind : Kind)
    (implementation : QueryImpl spec (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)))
    (quiet : ∀ query, Bounded kind 0 (implementation query)) (work : OracleComp spec Value) :
    Bounded kind 0 (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_bound kind 0 value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_zero kind _ _ (quiet query) ih

private theorem core_zero (setup : Setup base KemSK) (kind : Kind) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain) :
    Bounded kind 0 (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore
      (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) := by
  cases query <;> first
    | exact liftOld_bound kind _ 0 (RegistrationNativeKemBeaconFootprint.primitive_quiet setup kind owner oneTime _)
    | (intro owners environment; simp [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore,
        StateT.run_lift, StateT.run_map, predicate, isQueryBoundP_query_iff])

private theorem agreement_step (setup : Setup base KemSK) (kind : Kind) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain) :
    Bounded kind 0 (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
      (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
  exact bind_zero kind _ _ (liftOld_bound kind _ 0 (RegistrationNativeKemBeaconFootprint.updateEnv_quiet kind _))
    (fun _ => core_zero setup kind owner oneTime query)

/-- Any adaptive actual Beacon agreement continuation is quiet for private indexed capabilities under arbitrary root and primitive replies. -/
theorem agreement_zero (setup : Setup base KemSK) (kind : Kind) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp RegistrationAgreementExecutor.Spec Value) :
    Bounded kind 0 (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
      (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work) :=
  simulate_zero RegistrationAgreementExecutor.Spec kind _ (agreement_step setup kind owner oneTime) work

private theorem authentication_zero (setup : Setup base KemSK) (kind : Kind)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec Value) :
    RegistrationNativeKemBeaconFootprint.Bounded (n := n) (source := source) (Auxiliary := Auxiliary) kind 0
      (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work) :=
  RegistrationNativeKemBeaconFootprint.simulate_zero RegistrationAuthenticationExecutor.Spec kind _
    (RegistrationNativeKemBeaconFootprint.authentication_quiet setup kind) work

private theorem record_zero (setup : Setup base KemSK) (kind : Kind) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRecordPrimitives.Spec Value) :
    RegistrationNativeKemBeaconFootprint.Bounded (n := n) (source := source) (Auxiliary := Auxiliary) kind 0
      (simulateQ (RegistrationNativeBeaconFrontend.record setup wire) work) :=
  RegistrationNativeKemBeaconFootprint.simulate_zero RegistrationRecordPrimitives.Spec kind _
    (RegistrationNativeKemBeaconFootprint.record_quiet setup kind wire) work

private theorem updatePhase_zero (kind : Kind) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    RegistrationNativeKemBeaconFootprint.Bounded (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) kind 0
      (RegistrationNativeBeaconFrontend.updatePhase index phase) :=
  RegistrationNativeKemBeaconFootprint.modify_quiet kind _

/-- Writing back the stored pending phase after a rejected response (c5ed42a8) makes no private call. -/
private theorem restore_zero (kind : Kind) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) (value : Value) :
    RegistrationNativeKemBeaconFootprint.Bounded (n := n) (KemSK := KemSK) (source := source) (Auxiliary := Auxiliary) kind 0
      (RegistrationNativeBeaconFrontend.updatePhase index phase >>= fun _ => pure value) := by
  intro owners environment
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
  trivial

attribute [local irreducible] RegistrationBeaconRecordExecutor.begin RegistrationAgreementExecutor.beacon
  RegistrationResponseExecutor.begin RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld
  RegistrationNativeBeaconFrontend.record RegistrationNativeBeaconFrontend.abort

private theorem afterAuthentication_zero (setup : Setup base KemSK) (kind : Kind) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) :
    Bounded kind 0 (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication
      (n := n) (E := E) (Auxiliary := Auxiliary) setup wire index owner oneTime accepted) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication
  simp only [seqRight_eq_bind]
  apply bind_zero kind _ _ (agreement_zero setup kind owner oneTime _)
  intro agreed
  repeat first
    | exact pure_bound kind 0 _
    | exact liftOld_bound kind _ 0 (RegistrationNativePlatformPublicAdapterArchivalKemBeaconCaps.install_zero kind _ _ _)
    | (apply bind_zero kind _ _ (liftOld_bound kind _ 0 (RegistrationNativeKemBeaconFootprint.abort_quiet kind _)); intro aborted)
    | (apply bind_zero kind _ _ (liftOld_bound kind _ 0 (record_zero setup kind wire _)); intro opened)
    | split

/-- Complete actual corrected Finish has no indexed private creation/reveal operation under arbitrary root/HMAC replies, including every unsuccessful prefix. -/
theorem finish_zero (setup : Setup base KemSK) (kind : Kind) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Bounded kind 0 (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish
      (n := n) (source := source) (E := E) (Auxiliary := Auxiliary) setup wire index packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish
  simp only [seqRight_eq_bind]
  apply bind_zero kind _ _ (liftOld_bound kind _ 0 (RegistrationNativeKemBeaconFootprint.get_quiet kind))
  intro owners
  repeat first
    | exact pure_bound kind 0 _
    | exact afterAuthentication_zero setup kind wire _ _ _ _
    | exact liftOld_bound kind _ 0 (restore_zero kind _ _ _)
    | (apply bind_zero kind _ _ (liftOld_bound kind _ 0 (updatePhase_zero kind _ _)); intro changed)
    | (apply bind_zero kind _ _ (liftOld_bound kind _ 0 (authentication_zero setup kind _)); intro checked)
    | (apply bind_zero kind _ _ (liftOld_bound kind _ 0 (RegistrationNativeKemBeaconFootprint.abort_quiet kind _)); intro aborted)
    | split

/-- Joining the actual local owner/environment around the controller preserves its private indexed bill and adds no private operation. -/
theorem beacon_bound (kind : Kind)
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := RegistrationServerRoleBackend.State) Value)
    (cap : Nat) (bounded : Bounded kind cap work) :
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon work).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) cap := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (get_zero kind)
  intro before _reached
  rw [← Nat.add_zero cap]
  apply isQueryBoundP_bind (bounded before.beacons _)
  intro result _reached
  apply isQueryBoundP_bind (m := 0) (get_zero kind)
  intro current _reached
  apply isQueryBoundP_bind (m := 0)
  · apply old_bound kind _ 0
    simp [RegistrationNativeKemServerInterface.put, RegistrationNativeKemCompilerFootprint.predicate, isQueryBoundP_query_iff]
  · intro returned _reached
    exact isQueryBoundP_pure _ _ 0

/-- Complete actual corrected Finish contributes zero indexed KEM creations or private-key reveals to the outer archival client. -/
theorem finish_client_zero (setup : Setup base KemSK) (kind : Kind) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) setup wire index packet)).IsQueryBoundP
      (predicate (KemSK := KemSK) kind) 0 :=
  beacon_bound kind _ 0 (finish_zero setup kind wire index packet)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.liftOld_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.liftOld_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.agreement_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.agreement_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.finish_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.finish_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.beacon_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.beacon_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.finish_client_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeaconCaps.finish_client_zero
