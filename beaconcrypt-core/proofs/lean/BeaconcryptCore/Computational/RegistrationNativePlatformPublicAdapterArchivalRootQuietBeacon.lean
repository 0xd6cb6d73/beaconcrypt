-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix
/-! Every actual corrected Beacon Finish excludes the Server encapsulation getter on all source replies, while retaining its root, pool-decapsulation, authentication, record and install effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent (ActualQuiet)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev M := RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)
def Quiet (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) : Prop :=
  ∀ owners environment, ((work.run owners).run environment).AllQueriesSatisfy (ActualQuiet (KemSK := KemSK))

private theorem pure_quiet (value : Value) : Quiet (pure value : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value) := by
  intro owners environment
  simp only [StateT.run_pure]
  trivial

private theorem bind_quiet
    (work : M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Value)
    (next : Value → M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) Next)
    (first : Quiet work) (later : ∀ value, Quiet (next value)) : Quiet (work >>= next) := by
  intro owners environment
  rw [StateT.run_bind, StateT.run_bind]
  exact allQueriesSatisfy_bind (first owners environment) (fun middle => later middle.1.1 middle.1.2 middle.2)

private theorem simulate_safe {J : Type} (oracle : OracleSpec J)
    (implementation : QueryImpl oracle (OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy (ActualQuiet (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy (ActualQuiet (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (safe query) ih

/-- A literal World-only source continuation retains its entire source AST without a Server getter. -/
theorem world_quiet (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (safe : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld (E := E) work) := by
  intro owners environment
  have safeWorld :
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualWorld (source := source) (E := E) (KemSK := KemSK))
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict ((work.run owners).run environment) (safe owners environment))).AllQueriesSatisfy
          (ActualQuiet (KemSK := KemSK)) := by
    apply simulate_safe
    intro query
    simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualWorld, ActualQuiet]
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict_source] at safeWorld
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
    QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterArchivalRootBeacon.liftOld,
    RegistrationNativePlatformPublicAdapterArchivalRootBeacon.ofOld, StateT.run] using safeWorld


def KernelQuiet : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain → Prop
  | .inl (.inr (.inr _)) => False
  | _ => True

private theorem simulate_valid {J : Type} (oracle : OracleSpec J) (predicate : oracle.Domain → Prop)
    (implementation : QueryImpl oracle (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)))
    (safe : ∀ query, predicate query → Quiet (implementation query))
    (work : OracleComp oracle Value) (valid : work.AllQueriesSatisfy predicate) : Quiet (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_quiet value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_quiet _ _ (safe query ((allQueriesSatisfy_query_bind_iff _ _ _).mp valid).1)
      (fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp valid).2 reply))

private theorem kernel_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.ActualSpec KemSK).Domain) (valid : KernelQuiet query) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) := by
  rcases query with (otherQuery | (poolQuery | key)) | request
  · exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.sample_quiet _)
  · intro owners environment
    simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual, StateT.run_lift,
      map_eq_bind_pure_comp, allQueriesSatisfy_query_bind_iff, ActualQuiet]
  · exact False.elim valid
  · intro owners environment
    simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.actual, StateT.run_lift,
      map_eq_bind_pure_comp, allQueriesSatisfy_query_bind_iff, ActualQuiet]

/-- Every actual Beacon agreement primitive excludes the Server getter, including absent ciphertexts and decapsulation failures. -/
theorem core_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (query : RegistrationAgreementExecutor.Spec.Domain) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreementCore (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime query) := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrimitiveFactor.agreementCore]
  apply simulate_valid _ KernelQuiet _ (kernel_quiet setup owner oneTime)
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.actualBeacon,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, RegistrationNativeKemInterface.beacon,
    RegistrationNativeKemInterface.other, KernelQuiet, map_eq_bind_pure_comp]
  rename_i ciphertext
  cases ciphertext <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.old, KernelQuiet, map_eq_bind_pure_comp]


private theorem simulate_quiet {J : Type} (oracle : OracleSpec J)
    (implementation : QueryImpl oracle (M (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary)))
    (safe : ∀ query, Quiet (implementation query)) (work : OracleComp oracle Value) : Quiet (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_quiet value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_quiet _ _ (safe query) ih

/-- The actual logged Beacon agreement remains getter-free under every possible primitive/root reply. -/
theorem agreement_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (work : OracleComp RegistrationAgreementExecutor.Spec Value) :
    Quiet (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement (n := n) (E := E) (Auxiliary := Auxiliary) setup owner oneTime) work) := by
  apply simulate_quiet
  intro query
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement
  exact bind_quiet _ _ (world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _))
    (fun _ => core_quiet setup owner oneTime query)

/-- The full actual first-record/open/install/abort continuation adds no Server getter on any branch. -/
theorem afterAuthentication_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.afterAuthentication (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime authenticated) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.source_factor]
  exact bind_quiet _ _ (agreement_quiet setup owner oneTime _)
    (fun agreed => world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner agreed))


private theorem choice_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.sourceChoice (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime reply) := by
  cases reply with
  | fail error | div => exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
  | ok response =>
    cases response with
    | Err previous => cases previous with
      | Rejected _ => exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _)
      | Aborted _ => exact world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _)
    | Ok authenticated => exact afterAuthentication_quiet setup wire index owner oneTime authenticated

/-- Complete actual corrected Finish is getter-free even for missing owners, terminal phases, moved InitSent errors, failed authentication and failed installation. -/
theorem finish_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    Quiet (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) (Auxiliary := Auxiliary)
      setup wire index packet) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.source_factor]
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.factored
  apply bind_quiet _ _ (world_quiet _ RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.get_quiet)
  intro owners
  cases found : owners[index]? with
  | none => exact pure_quiet _
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => exact pure_quiet _
    | initSent pending oneTime =>
      dsimp only
      cases aborted : pending.aborted_state with
      | fail error | div => exact pure_quiet _
      | ok control =>
        dsimp only
        exact bind_quiet _ _ (world_quiet _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending control packet))
          (fun reply => choice_quiet setup wire index owner oneTime reply)


/-- The actual outer Native get/body/get/put wrapper preserves getter exclusion jointly with every final owner and environment field. -/
theorem beacon_quiet
    (work : RegistrationNativePlatformPublicAdapterArchivalRootBeacon.M (n := n) (source := source) (E := E) (KemSK := KemSK)
      (Auxiliary := RegistrationServerRoleBackend.State) Value) (safe : Quiet work) :
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon work).AllQueriesSatisfy (ActualQuiet (KemSK := KemSK)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemServerInterface.get, ActualQuiet]
  · intro before
    apply allQueriesSatisfy_bind (safe before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world))
    intro result
    apply allQueriesSatisfy_bind
    · simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemServerInterface.get, ActualQuiet]
    · intro current
      simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
        RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativeKemServerInterface.put, map_eq_bind_pure_comp, allQueriesSatisfy_query_bind_iff, ActualQuiet]

/-- No complete actual source Finish reaches an exposed Server encapsulation getter; the result holds for all replies and raw optional response branches. -/
theorem finish_source_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish (n := n) (source := source) (E := E) setup wire index packet)).AllQueriesSatisfy
        (ActualQuiet (KemSK := KemSK)) :=
  beacon_quiet _ (finish_quiet setup wire index packet)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.world_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.world_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.core_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.core_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.agreement_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.agreement_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.afterAuthentication_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.afterAuthentication_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.finish_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.finish_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.beacon_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.beacon_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.finish_source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon.finish_source_quiet

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootQuietBeacon
