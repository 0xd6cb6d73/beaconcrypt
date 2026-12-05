-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon
import BeaconcryptCore.Computational.RegistrationAgreementRootBounds
/-! Actual root-aware source query bounds, derived on the original query tree and all reply branches. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev M := RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)

def IsRoot : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl _) => True
  | _ => False
instance : DecidablePred (IsRoot (n := n) (source := source) (E := E) (KemSK := KemSK))
  | .inr (.inl _) => inferInstanceAs (Decidable True)
  | .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inl _ => inferInstanceAs (Decidable False)

/-- An embedded ordinary KEM program contains no private root request. -/
theorem embedded_zero
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) :
    (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed work).IsQueryBoundP (IsRoot (KemSK := KemSK)) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  intro query _
  simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, IsRoot, isQueryBoundP_query_iff]

/-- A lifted actual Beacon operation retains its exact nested states and adds no private root query. -/
theorem liftOld_zero (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work).run owners).run environment).IsQueryBoundP
      (IsRoot (KemSK := KemSK)) 0 := by
  exact embedded_zero _

/-- Each actual Beacon agreement primitive makes one root call exactly when it is a root request. -/
theorem core_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query).run owners).run environment).IsQueryBoundP
      (IsRoot (KemSK := KemSK)) (if RegistrationAgreementRootBounds.counted query then 1 else 0) := by
  cases query <;> simp only [RegistrationAgreementRootBounds.counted, ite_true, ite_false,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore]
  all_goals first
    | exact liftOld_zero _ owners environment
    | simp [StateT.run_lift, IsRoot, isQueryBoundP_query_iff]

/-- The logged actual agreement callback has the same per-request root charge. -/
theorem agreement_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query).run owners).run environment).IsQueryBoundP
      (IsRoot (KemSK := KemSK)) (if RegistrationAgreementRootBounds.counted query then 1 else 0) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement, StateT.run_bind]
  rw [← Nat.zero_add (if RegistrationAgreementRootBounds.counted query then 1 else 0)]
  apply isQueryBoundP_bind (liftOld_zero _ owners environment)
  intro middle _
  exact core_bound setup owner oneTime query middle.1.2 middle.2

/-- Adaptive actual agreement runs preserve the original root budget through both evolving source states. -/
theorem agreement_program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp RegistrationAgreementExecutor.Spec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP RegistrationAgreementRootBounds.counted cap)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work).run owners).run environment).IsQueryBoundP
      (IsRoot (KemSK := KemSK)) cap := by
  induction work using OracleComp.inductionOn generalizing cap owners environment with
  | pure value => simp [simulateQ_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have cost : (if RegistrationAgreementRootBounds.counted query then 1 else 0) +
        (if RegistrationAgreementRootBounds.counted query then cap - 1 else cap) = cap := by grind
    simpa only [cost] using isQueryBoundP_bind (agreement_bound setup owner oneTime query owners environment)
      (fun middle _ => ih middle.1.1 _ (bounded.2 middle.1.1) middle.1.2 middle.2)

/-- The actual post-authentication Beacon agreement and all its continuations make at most one root request. -/
theorem afterAuthentication_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime authenticated).run owners).run environment).IsQueryBoundP (IsRoot (KemSK := KemSK)) 1 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.source_factor]
  simp only [StateT.run_bind]
  rw [← Nat.add_zero 1]
  apply isQueryBoundP_bind (agreement_program_bound setup owner oneTime _ 1
    (RegistrationAgreementRootBounds.beacon authenticated) owners environment)
  intro agreed _
  exact liftOld_zero _ agreed.1.2 agreed.2

private theorem choice_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.sourceChoice (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime reply).run owners).run environment).IsQueryBoundP (IsRoot (KemSK := KemSK)) 1 := by
  cases reply with
  | fail error | div => exact (liftOld_zero _ owners environment).mono (by decide)
  | ok reply => cases reply with
    | Err previous => cases previous <;> exact (liftOld_zero _ owners environment).mono (by decide)
    | Ok authenticated => exact afterAuthentication_bound setup wire index owner oneTime authenticated owners environment

/-- Every actual Beacon Finish branch makes at most one root query, including authentication and installation failures. -/
theorem finish_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary)
      setup wire index packet).run owners).run environment).IsQueryBoundP (IsRoot (KemSK := KemSK)) 1 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.source_factor]
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.factored
  simp only [StateT.run_bind]
  rw [← Nat.zero_add 1]
  apply isQueryBoundP_bind (liftOld_zero _ owners environment)
  intro opening _
  cases found : opening.1.1[index]? with
  | none => simp only [StateT.run_pure]; trivial
  | some owner =>
    simp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => simp only [StateT.run_pure]; trivial
    | initSent pending oneTime =>
      simp only
      cases aborted : pending.aborted_state with
      | fail error | div => simp only [StateT.run_pure]; trivial
      | ok control =>
        simp only [StateT.run_bind]
        rw [← Nat.zero_add 1]
        apply isQueryBoundP_bind (liftOld_zero _ opening.1.2 opening.2)
        intro reply _
        exact choice_bound setup wire index owner oneTime reply.1.1 reply.1.2 reply.2

/-- The actual source Finish wrapper keeps the same one-root cap through native get and put. -/
theorem beacon_finish_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) setup wire index packet)).IsQueryBoundP
        (IsRoot (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  rw [← Nat.zero_add 1]
  apply isQueryBoundP_bind (embedded_zero _)
  intro before _
  rw [← Nat.add_zero 1]
  apply isQueryBoundP_bind (finish_bound setup wire index packet before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world))
  intro result _
  apply isQueryBoundP_bind (n := 0) (m := 0) (embedded_zero _)
  intro current _
  apply isQueryBoundP_bind (n := 0) (m := 0) (embedded_zero _)
  intro _ _
  trivial

/-- The literal public Finish low callback makes at most one actual private root query. -/
theorem low_finish_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (index : Nat) (raw : Slice U8) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free (n := n) (source := source) (E := E) setup checks
      (.inl (.inr (.finish index raw)))).IsQueryBoundP (IsRoot (KemSK := KemSK)) 1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootTyped.free,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter, simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler]
  exact (isQueryBoundP_map_iff _ _ _).2 (beacon_finish_bound setup _ index _)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.IsRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.IsRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.embedded_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.embedded_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.liftOld_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.liftOld_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.core_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.core_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.agreement_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.agreement_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.agreement_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.agreement_program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.afterAuthentication_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.afterAuthentication_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.finish_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.finish_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.beacon_finish_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.beacon_finish_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.low_finish_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootQueryBounds.low_finish_bound
