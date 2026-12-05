-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape
/-! The complete corrected Beacon Finish has no Server-token retain and no exposed Server encapsulation getter. The certificate covers all source branches, root requests and indexed Beacon decapsulation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (Spec)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Quiet : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inr (.retain _)) => False
  | .inr (.inl (.inl (.inr (.inr _)))) => False
  | _ => True

private theorem simulate_all {J : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy (Quiet (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy (Quiet (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (safe query) ih

private theorem simulate_valid {J : Type} {oracle : OracleSpec J} (predicate : J → Prop)
    (implementation : QueryImpl oracle (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, predicate query → (implementation query).AllQueriesSatisfy (Quiet (KemSK := KemSK)))
    (work : OracleComp oracle Value) (valid : work.AllQueriesSatisfy predicate) :
    (simulateQ implementation work).AllQueriesSatisfy (Quiet (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp valid
    exact allQueriesSatisfy_bind (safe query conditions.1) (fun reply => ih reply (conditions.2 reply))

def KernelQuiet : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain → Prop
  | .inl (.inr (.inr _)) => False
  | _ => True

private theorem beacon_kernel_quiet (handle : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some handle) selected).AllQueriesSatisfy
      (KernelQuiet (KemSK := KemSK)) := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, allQueriesSatisfy_pure,
    allQueriesSatisfy_query_iff, KernelQuiet]
  case decapsulate ciphertext =>
    cases ciphertext with
    | none => trivial
    | some ciphertext =>
      apply (isQueryBound_map_iff _ _ () _ _).2
      exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- Every proof-directed actual World-only continuation excludes both Server-only capabilities. -/
theorem world_quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  apply simulate_all
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, Quiet]

/-- Every actual Beacon primitive routes only native coins, indexed pool operations and roots; it cannot issue either excluded Server capability. -/
theorem primitive_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) (valid : KernelQuiet query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  rcases query with (otherQuery | kemQuery) | request
  · apply simulate_all
    intro coin
    simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, Quiet]
  · cases kemQuery with
    | inl pool => simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, Quiet]
    | inr key => exact False.elim valid
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, Quiet]

/-- The mutable source request journal and every Beacon agreement query retain the capability exclusion without root admission assumptions. -/
theorem agreement_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime selected).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact simulate_valid KernelQuiet _ (primitive_quiet setup owner oneTime) _ (beacon_kernel_quiet owner.kemHandle selected)


/-- Arbitrary adaptive Beacon agreement work excludes the Server-only capabilities while retaining the actual changing request journal. -/
theorem agreement_program_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn generalizing environment with
  | pure value => simp only [simulateQ_pure, StateT.run_pure]; trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (agreement_quiet setup owner oneTime query environment)
      (fun result => ih result.1 result.2)
/-- Full actual Beacon agreement followed by first-record/open/install/abort retains admission with no caller root-shape condition. -/
theorem afterAuthentication_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) setup wire index owner oneTime authenticated).run owners).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  change (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2).AllQueriesSatisfy _
  apply allQueriesSatisfy_bind (agreement_program_quiet setup owner oneTime _ environment)
  intro agreed
  exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _) owners agreed.2

/-- Every accepted/rejected/failed response branch retains source root admission internally. -/
theorem choice_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) setup wire index owner oneTime reply).run owners).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  cases reply with
  | fail error | div => exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | ok reply => cases reply with
    | Err previous => cases previous with
      | Rejected _ => exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment
      | Aborted _ => exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
    | Ok authenticated => exact afterAuthentication_quiet setup wire index owner oneTime authenticated owners environment

private theorem active_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) setup wire index owner oneTime pending aborted packet).run owners).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active, StateT.run_bind]
  apply allQueriesSatisfy_bind (world_quiet _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment)
  intro checked
  exact choice_quiet setup wire index owner oneTime checked.1.1 checked.1.2 checked.2

/-- The complete actual moved-phase Finish controller retains source root admission on every owner, authentication and failure branch. -/
theorem finish_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) setup wire index packet).run owners).run environment).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish, StateT.run_bind, StateT.run_get, pure_bind]
  cases found : owners[index]? with
  | none => trivial
  | some owner =>
    cases phase : owner.phase with
    | fresh | freshWithCoins scalar | established completed | aborted control =>
      simp only [phase, StateT.run_pure]
      trivial
    | initSent pending oneTime =>
      simp only [phase]
      cases abortedEq : pending.aborted_state with
      | fail error | div => trivial
      | ok control => exact active_quiet setup wire index owner oneTime pending control packet owners environment


/-- Complete actual Finish, including its opening read and final native commit, issues neither excluded Server capability on any branch. -/
theorem beacon_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish (n := n) (source := source) (E := E) setup wire index packet).AllQueriesSatisfy
      (Quiet (KemSK := KemSK)) := by
  change (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)).AllQueriesSatisfy _
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, Quiet]
  · intro opened
    apply allQueriesSatisfy_bind (finish_quiet setup wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
    intro body
    simp [RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit,
      simulateQ_bind, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, Quiet]
    intro current
    apply (isQueryBound_map_iff _ _ () _ _).2
    exact (allQueriesSatisfy_query_iff _ _).2 trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.world_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.world_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.primitive_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.primitive_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.agreement_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.agreement_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.agreement_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.agreement_program_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.afterAuthentication_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.afterAuthentication_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.choice_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.choice_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.finish_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.finish_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.beacon_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuietBeacon.beacon_quiet
