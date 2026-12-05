-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTyped
/-! Root admission is derived from the complete candidate-free callback AST. Literal callbacks issue no honest root; agreement callbacks retain the actual FF32 prefix and PQXDH label on every possible reply path. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission
open RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission (Admitted)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (Spec)
variable {n : Nat} {I KemSK E Auxiliary Value Next : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem simulate_all {J : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, (implementation query).AllQueriesSatisfy (Admitted (KemSK := KemSK)))
    (work : OracleComp oracle Value) :
    (simulateQ implementation work).AllQueriesSatisfy (Admitted (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (safe query) ih

private theorem simulate_valid {J : Type} {oracle : OracleSpec J} (predicate : J → Prop)
    (implementation : QueryImpl oracle (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (safe : ∀ query, predicate query → (implementation query).AllQueriesSatisfy (Admitted (KemSK := KemSK)))
    (work : OracleComp oracle Value) (valid : work.AllQueriesSatisfy predicate) :
    (simulateQ implementation work).AllQueriesSatisfy (Admitted (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp valid
    exact allQueriesSatisfy_bind (safe query conditions.1) (fun reply => ih reply (conditions.2 reply))

/-- Every proof-directed literal callback retains root admission without a source or successful-run premise. -/
theorem literal_admitted
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK))) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed).AllQueriesSatisfy (Admitted (KemSK := KemSK)) := by
  apply simulate_all
  rintro ⟨(query | (poolQuery | key)) | (rootRequest | publicQuery), valid⟩
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Admitted]
  · cases poolQuery with
    | create | reveal handle => simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Admitted]
    | decapsulate handle ciphertext => exact False.elim valid
  · exact False.elim valid
  · exact False.elim valid
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, Admitted]

/-- Every proof-directed World-only source continuation retains root admission on every actual World reply. -/
theorem world_admitted (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  apply simulate_all
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, Admitted]

def KernelAdmitted : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain → Prop
  | .inr selected => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted selected.1
  | _ => True

/-- The candidate-free Beacon primitive preserves literal source root admission; classical samplers and KEM operations add no honest-root request. -/
theorem primitive_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) (valid : KernelAdmitted query) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  rcases query with (otherQuery | kemQuery) | request
  · apply simulate_all
    intro coin
    simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, Admitted]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, Admitted]
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, allQueriesSatisfy_query_iff, Admitted, KernelAdmitted] using valid

private theorem beacon_kernel_admitted (handle : Nat)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (valid : RegistrationNativePlatformPublicAdapterArchivalWordQueries.Admitted selected) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some handle) selected).AllQueriesSatisfy
      (KernelAdmitted (KemSK := KemSK)) := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, allQueriesSatisfy_pure,
    allQueriesSatisfy_query_iff, KernelAdmitted]
  case root request => exact valid
  case decapsulate ciphertext =>
    cases ciphertext with
    | none => trivial
    | some ciphertext =>
      apply (isQueryBound_map_iff _ _ () _ _).2
      exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- The complete actual mutable request-log callback retains the source-derived root prefix and label for each admitted Word controller query. -/
theorem agreement_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (valid : RegistrationNativePlatformPublicAdapterArchivalWordQueries.Admitted selected)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime selected).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  apply (isQueryBound_map_iff _ _ () _ _).2
  exact simulate_valid KernelAdmitted _ (primitive_admitted setup owner oneTime) _
    (beacon_kernel_admitted owner.kemHandle selected valid)

/-- The full adaptive Word agreement retains root admission with its actual evolving private request journal. -/
theorem agreement_program_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value)
    (valid : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalWordQueries.Admitted)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  refine IsQueryBound.simulateQ_run_of_step (combine := fun (_ _ : Unit) => ())
    (mapBudget := fun (_ : Unit) => ()) (stepBudget := fun _ (_ : Unit) => ()) valid ?_ ?_ ?_ environment
  · exact fun first rest => allQueriesSatisfy_bind first rest
  · exact fun query _ state admitted => agreement_admitted setup owner oneTime query admitted state
  · exact fun _ _ _ => rfl

/-- Full actual Beacon agreement followed by first-record/open/install/abort retains admission with no caller root-shape condition. -/
theorem afterAuthentication_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) setup wire index owner oneTime authenticated).run owners).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  change (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2).AllQueriesSatisfy _
  apply allQueriesSatisfy_bind (agreement_program_admitted setup owner oneTime _
    (RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_admitted authenticated) environment)
  intro agreed
  exact world_admitted _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _) owners agreed.2

/-- Every accepted/rejected/failed response branch retains source root admission internally. -/
theorem choice_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) setup wire index owner oneTime reply).run owners).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  cases reply with
  | fail error | div => exact world_admitted _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
  | ok reply => cases reply with
    | Err previous => cases previous with
      | Rejected _ => exact world_admitted _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment
      | Aborted _ => exact world_admitted _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment
    | Ok authenticated => exact afterAuthentication_admitted setup wire index owner oneTime authenticated owners environment

private theorem active_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) setup wire index owner oneTime pending aborted packet).run owners).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active, StateT.run_bind]
  apply allQueriesSatisfy_bind (world_admitted _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment)
  intro checked
  exact choice_admitted setup wire index owner oneTime checked.1.1 checked.1.2 checked.2

/-- The complete actual moved-phase Finish controller retains source root admission on every owner, authentication and failure branch. -/
theorem finish_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) setup wire index packet).run owners).run environment).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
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
      | ok control => exact active_admitted setup wire index owner oneTime pending control packet owners environment

private theorem ambient_admitted
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (KemSK := KemSK)) work).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  apply simulate_all
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, Admitted]

/-- The actual complete typed Beacon Finish wrapper retains admission, including its original native reads and state commit. -/
theorem beacon_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish (n := n) (source := source) (E := E) setup wire index packet).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  change (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)).AllQueriesSatisfy _
  apply allQueriesSatisfy_bind
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, Admitted]
  · intro opened
    apply allQueriesSatisfy_bind (finish_admitted setup wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
    intro body
    exact ambient_admitted _

/-- Every complete current typed callback has internally established root admission in its candidate-free AST. -/
theorem query_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  cases query with
  | inl coin => exact literal_admitted _ _
  | inr command =>
    cases command with
    | accept packet => exact RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted checks packet
    | finish index packet => exact beacon_admitted setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
    | _ => exact literal_admitted _ _

/-- Arbitrary adaptive higher continuations retain source-derived root admission on every possible native/Current reply. -/
theorem program_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire) work).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) :=
  simulate_all _ (query_admitted setup checks wire) work

/-- The complete actual admitted low source program has its root-input prefix and label established internally, without a caller whole-run or successful-run shape premise. -/
theorem low_program_admitted (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work).AllQueriesSatisfy
      (Admitted (KemSK := KemSK)) := by
  apply simulate_all
  intro query
  exact program_admitted setup checks RegistrationNativeConcreteCodec.wire _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.literal_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.literal_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.world_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.world_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.primitive_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.primitive_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.agreement_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.agreement_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.agreement_program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.agreement_program_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.afterAuthentication_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.afterAuthentication_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.choice_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.choice_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.finish_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.finish_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.beacon_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.beacon_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.query_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.query_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.program_admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAdmission.low_program_admitted
