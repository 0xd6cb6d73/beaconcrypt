-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily
/-! Honest root-call bounds follow the complete actual candidate-free callback AST. Literal operations contribute zero; complete Accept and Finish retain their source agreement controller's one-root cap on every reply path. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (Spec RootQuery)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem simulate_zero {J : Type} {oracle : OracleSpec J}
    (implementation : QueryImpl oracle (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))))
    (zero : ∀ query, (implementation query).IsQueryBoundP (RootQuery (KemSK := KemSK)) 0) (work : OracleComp oracle Value) :
    (simulateQ implementation work).IsQueryBoundP (RootQuery (KemSK := KemSK)) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  exact fun query _ => zero query

/-- Literal callback compilation introduces no honest root query on any possible reply branch. -/
theorem literal_zero
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (allowed : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal (E := E) (KemSK := KemSK))) :
    (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work allowed).IsQueryBoundP (RootQuery (KemSK := KemSK)) 0 := by
  apply simulate_zero
  rintro ⟨(query | (poolQuery | key)) | (rootRequest | publicQuery), valid⟩
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, RootQuery, isQueryBoundP_query_iff]
  · cases poolQuery with
    | create | reveal handle => simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, RootQuery, isQueryBoundP_query_iff]
    | decapsulate handle ciphertext => exact False.elim valid
  · exact False.elim valid
  · exact False.elim valid
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, RootQuery, isQueryBoundP_query_iff]

/-- Every literal actual World-only continuation contributes zero honest root calls while retaining all of its source operations. -/
theorem world_zero (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) work quiet).run owners).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 0 := by
  apply simulate_zero
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.wordWorld, RootQuery, isQueryBoundP_query_iff]

def KernelRoot : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain → Prop
  | .inr _ => True
  | _ => False
instance : DecidablePred (KernelRoot (KemSK := KemSK))
  | .inr _ => inferInstanceAs (Decidable True)
  | .inl _ => inferInstanceAs (Decidable False)

/-- The candidate-free primitive emits one root only for an honest root request; its actual classical sampler and KEM operations contribute zero. -/
theorem primitive_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime query).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) (if KernelRoot query then 1 else 0) := by
  rcases query with (otherQuery | kemQuery) | request
  · apply simulate_zero
    intro coin
    simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.coins, RootQuery, isQueryBoundP_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, RootQuery, KernelRoot, isQueryBoundP_query_iff]
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, RootQuery, KernelRoot, isQueryBoundP_query_iff]

private theorem primitive_program (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (KernelRoot (KemSK := KemSK)) cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.primitive (n := n) (E := E) setup owner oneTime) work).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) cap :=
  bounded.simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using primitive_bound (n := n) (E := E) setup owner oneTime query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using primitive_bound (n := n) (E := E) setup owner oneTime query)

private theorem beacon_kernel_bound (handle : Nat) (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon (KemSK := KemSK) (some handle) selected).IsQueryBoundP
      (KernelRoot (KemSK := KemSK)) (if RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root selected then 1 else 0) := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.beacon,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root,
    RegistrationAgreementRootBounds.counted, KernelRoot,
    isQueryBoundP_query_iff, isQueryBoundP_pure]
  rename_i ciphertext
  cases ciphertext with
  | none => trivial
  | some ciphertext =>
    apply (isQueryBoundP_map_iff _ _ _).2
    simp [isQueryBoundP_query_iff, KernelRoot]

/-- Actual logged Beacon query compilation preserves the original controller's zero/one root-call charge. -/
theorem agreement_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime selected).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) (if RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root selected then 1 else 0) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement,
    StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_lift, bind_pure_comp]
  apply (isQueryBoundP_map_iff _ _ _).2
  exact primitive_program setup owner oneTime _ _ (beacon_kernel_bound owner.kemHandle selected)

/-- The complete adaptive logged Word agreement preserves the source root cap for its actual evolving environment. -/
theorem agreement_program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root cap)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement (n := n) (E := E) setup owner oneTime) work).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using agreement_bound (n := n) (E := E) setup owner oneTime query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using agreement_bound (n := n) (E := E) setup owner oneTime query state) environment

/-- Complete Beacon agreement makes at most one source root call; first-record/open/install/abort adds none. -/
theorem afterAuthentication_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication (n := n) (E := E) setup wire index owner oneTime authenticated).run owners).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  change (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2).IsQueryBoundP _ 1
  rw [← Nat.add_zero 1]
  apply isQueryBoundP_bind (agreement_program_bound setup owner oneTime _ 1
    (RegistrationNativePlatformPublicAdapterArchivalWordQueries.beacon_roots authenticated) environment)
  intro agreed _
  exact world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _) owners agreed.2

private theorem choice_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) setup wire index owner oneTime reply).run owners).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  cases reply with
  | fail error | div => exact (world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment).mono (by decide)
  | ok reply => cases reply with
    | Err previous => cases previous with
      | Rejected _ => exact (world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored_quiet index owner _) owners environment).mono (by decide)
      | Aborted _ => exact (world_zero _ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner _) owners environment).mono (by decide)
    | Ok authenticated => exact afterAuthentication_bound setup wire index owner oneTime authenticated owners environment

private theorem active_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active (n := n) (E := E) setup wire index owner oneTime pending aborted packet).run owners).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active, StateT.run_bind]
  rw [← Nat.zero_add 1]
  apply isQueryBoundP_bind (world_zero _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet) owners environment)
  intro checked _
  exact choice_bound setup wire index owner oneTime checked.1.1 checked.1.2 checked.2

/-- Every complete corrected source Finish branch has the actual one-root call cap, including malformed/authentication failures. -/
theorem finish_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) setup wire index packet).run owners).run environment).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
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
      | ok control => exact active_bound setup wire index owner oneTime pending control packet owners environment

private theorem ambient_zero
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)) Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (KemSK := KemSK)) work).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 0 := by
  apply simulate_zero
  intro query
  simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, RootQuery, isQueryBoundP_query_iff]

/-- The full actual typed Beacon Finish native get/body/get/put wrapper preserves its one-root cap. -/
theorem beacon_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish (n := n) (source := source) (E := E) setup wire index packet).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  change (do
    let opened ← RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient
      (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)).IsQueryBoundP _ 1
  rw [← Nat.zero_add 1]
  apply isQueryBoundP_bind (n := 0) (m := 1)
  · simp [RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient, RootQuery, isQueryBoundP_query_iff]
  · intro opened _
    rw [← Nat.add_zero 1]
    exact isQueryBoundP_bind (finish_bound setup wire index packet opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
      (fun _ _ => ambient_zero _)

/-- Every actual higher typed callback has at most one honest root query; literal callbacks contribute zero. -/
theorem query_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire query).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  cases query with
  | inl coin => exact (literal_zero _ _).mono (by decide)
  | inr command =>
    cases command with
    | accept packet => exact RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_roots checks packet
    | finish index packet => exact beacon_bound setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet
    | _ => exact (literal_zero _ _).mono (by decide)

/-- The adaptive candidate-free higher compiler derives its root-call cap from the actual total callback count. -/
theorem program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (cap : Nat)
    (bounded : work.IsTotalQueryBound cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler (n := n) (source := source) (E := E) setup checks wire) work).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) cap := by
  have counted := (isQueryBoundP_true_iff work cap).2 bounded
  exact counted.simulateQ_of_step (fun query _ => query_bound setup checks wire query)
    (fun _ impossible => False.elim (impossible trivial))

/-- Actual raw parsing and result projection introduce at most their one unchanged typed callback. -/
theorem raw_query_bound (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    (RegistrationNativeRawAdapter.adapter wire query).IsTotalQueryBound 1 := by
  cases query with
  | inl coin => simp [RegistrationNativeRawAdapter.adapter, IsTotalQueryBound, isQueryBound_query_iff]
  | inr command =>
    cases command <;> simp only [RegistrationNativeRawAdapter.adapter]
    all_goals repeat split
    all_goals first
      | trivial
      | simp [IsTotalQueryBound, isQueryBound_map_iff, isQueryBound_query_iff]

/-- Literal public Slice admission and refused-send embedding introduce at most one unchanged native callback. -/
theorem native_query_bound (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query).IsTotalQueryBound 1 := by
  cases query with
  | inl query =>
    cases query <;> simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      RegistrationNativePlatformPublicAdapterInterface.adapter, IsTotalQueryBound, isQueryBound_query_iff]
  | inr refused =>
    cases refused <;> simp [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
      IsTotalQueryBound, isQueryBound_query_iff]

/-- The whole adaptive low source compiler derives its honest-root allowance from actual callback counts; each root then has its separately proved fixed byte operands. -/
theorem low_program_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) (cap : Nat)
    (bounded : work.IsTotalQueryBound cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks) work).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) cap := by
  have nativeCap := bounded.simulateQ_of_step native_query_bound
  have typedCap := nativeCap.simulateQ_of_step (raw_query_bound RegistrationNativeConcreteCodec.wire)
  have roots := program_bound (n := n) (source := source) (E := E) setup checks RegistrationNativeConcreteCodec.wire _ cap typedCap
  have compiled : RegistrationNativePlatformPublicAdapterArchivalWordTyped.free (n := n) (source := source) (E := E) setup checks =
      RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks RegistrationNativeConcreteCodec.wire ∘ₛ
        (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire ∘ₛ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter) := rfl
  rw [compiled, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose]
  exact roots

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.literal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.literal_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.world_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.world_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.primitive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.primitive_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.agreement_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.agreement_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.agreement_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.agreement_program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.afterAuthentication_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.afterAuthentication_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.finish_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.finish_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.beacon_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.beacon_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.raw_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.raw_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.native_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.native_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.low_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.low_program_bound
