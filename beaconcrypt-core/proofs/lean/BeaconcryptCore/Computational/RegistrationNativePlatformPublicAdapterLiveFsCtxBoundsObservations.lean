-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsKnown
import VCVio.OracleComp.QueryTracking.QueryBound

/-! Concrete record observation accounting works over an arbitrary oracle base. Every public command preserves the actual disclosure observations and every read adds at most one. Full reply/core/backend states stay in raw support; no challenger interpretation or generic client discipline is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT WordState ι : Type}
variable {spec : OracleSpec ι}

theorem low_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp spec)))
    (lastOf : ObsT → Option Root)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (before : StateG Root source KemSK × WordState)
    (result : Low.Range query × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (lowG lastOf currentScope) word query).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  rcases before with ⟨client, privateState⟩
  simp only [stack_apply, support_map] at supported
  change result ∈ (fun z => (z.1.1, (z.1.2, z.2))) '' support
    ((word .view).run privateState >>= fun view =>
      (word (.low view.1.parsed query)).run view.2 >>= fun low =>
        pure ((low.1.1, afterLowG lastOf currentScope query low.1.1 low.1.2 view.1 client), low.2)) at supported
  rcases supported with ⟨actual, first, rfl⟩
  simp only [mem_support_bind_iff, mem_support_pure_iff] at first
  rcases first with ⟨view, _viewSupport, low, _lowSupport, rfl⟩
  rfl
/-- Any original low program preserves the observation list, whatever Word replies it receives. -/
theorem low_program_observations {Value : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp spec)))
    (lastOf : ObsT → Option Root)
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp Low Value) (before : StateG Root source KemSK × WordState)
    (result : Value × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((simulateQ (stack (lowG lastOf currentScope) word) work).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query (stack (lowG lastOf currentScope) word)
    (fun state => state.1.history.observations = before.1.history.observations)
    (fun query state same reached first =>
      (low_observations word lastOf currentScope query state reached first).trans same)
    work before rfl result supported


theorem public_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp spec)))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG Root source KemSK × WordState)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (ledgerLowG lastOf crypto serverKid bounds) word query).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  rcases before with ⟨client, privateState⟩
  rw [stack_apply] at supported
  change result ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ word
      ((simulateQ (lowG lastOf (scopeG query client))
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P) query).run client.ledger)).run client >>= fun reached =>
        pure (reached.1.1, { reached.2 with ledger := reached.1.2 }))).run privateState) at supported
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run,
    Functor.map_map, support_map] at supported
  rcases supported with ⟨actual, ran, rfl⟩
  exact low_program_observations word lastOf (scopeG query client) _ (client, privateState) actual ran

/-- An arbitrary target oracle can restrict replies but cannot add an observation to the free read continuation. -/
theorem read_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp spec)))
    (refused : Option Nat) (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Root source KemSK) (privateState : WordState)
    (result : (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK) ×
      StateG Root source KemSK) × WordState)
    (supported : result ∈ support ((simulateQ word ((readG refused request).run before)).run privateState)) :
    result.1.2.history.observations.length ≤ before.history.observations.length + 1 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readG_observations
    (ObsT := ObsT) refused request before result.1
  apply OracleComp.support_simulateQ_run'_subset word _ privateState
  rw [StateT.run'_eq, support_map]
  exact ⟨result, supported, rfl⟩

theorem query_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp spec)))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Root source KemSK) (privateState : WordState)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Range query × (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) word query).run
      (before, privateState))) :
    result.2.1.history.observations.length ≤ before.history.observations.length +
      (if query.isRight = true then 1 else 0) := by
  cases query with
  | inl query =>
    simpa using (congrArg List.length
      (public_observations word lastOf crypto serverKid bounds query (before, privateState) result supported)).le
  | inr request =>
    rcases OracleComp.mem_support_map_peel _ _ supported with ⟨actual, first, rfl⟩
    simpa using read_observations word refused request before privateState actual first
/-- The original adaptive read allowance bounds final history length under any stateful Word service. -/
theorem history_bound {Value : Type}
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState (OracleComp spec)))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P) Value) (qRead : Nat)
    (bounded : work.IsQueryBoundP (fun query => query.isRight = true) qRead)
    (before : StateG Root source KemSK × WordState) :
    ∀ result ∈ support ((simulateQ (stack (ledgerG lastOf crypto serverKid bounds refused) word) work).run before),
      result.2.1.history.observations.length ≤ before.1.history.observations.length + qRead := by
  apply IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (impl := stack (ledgerG lastOf crypto serverKid bounds refused) word)
    (p := fun query => query.isRight = true)
    (fun state : StateG Root source KemSK × WordState => state.1.history.observations.length)
  · intro query counted state reached supported
    simpa only [counted, ite_true] using
      query_observations word lastOf crypto serverKid bounds refused query state.1 state.2 reached supported
  · intro query uncounted state reached supported
    simpa only [uncounted, Bool.false_eq_true, ite_false, Nat.add_zero] using
      query_observations word lastOf crypto serverKid bounds refused query state.1 state.2 reached supported
  · exact bounded


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_program_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.low_program_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.public_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.public_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.query_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.query_observations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.history_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.history_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_observations includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.readG_observations,
  OracleComp.support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.query_observations includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.public_observations,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.read_observations]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.history_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.query_observations,
  OracleComp.IsQueryBoundP.cost_le_of_mem_support_run_simulateQ]
