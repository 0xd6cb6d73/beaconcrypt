-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceRootMemo

/-! The actual cold Slot state has known-only native roots and an empty root memo. Its real root leaf and observed adaptive root programs preserve the combined local invariant, while keeping every result, observation and reached state. This is an internal induction layer; it is not a client certificate or a nonce exclusion theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeSecretWord (Word)
open PqxdhCorrelatedExtractFamily (Message)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- The actual native table and actual memo satisfy their two coordinated local invariants. -/
def RootStateInvariant (index : Nat) (before : State n source P KemSK) : Prop :=
  AtomRootTable before.1.1.roots ∧ RootMemoInvariant index before.2

/-- Literal cold construction supplies both local root conditions internally, for any actual native input. -/
theorem root_state_cold (index : Nat) (before : RegistrationNativeKemServerState.State n source × P) :
    RootStateInvariant index (cold (KemSK := KemSK) before) := by
  constructor
  · intro descriptor selected
    change CellService.Handle.known _ = CellService.Handle.root at selected
    cases selected
  · exact root_memo_initial index

/-- The actual leaf preserves the memo condition on its SAME reached optional reply and full state. -/
theorem root_leaf_memo_invariant (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : State n source P KemSK)
    (held : RootMemoInvariant index before.2) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    RootMemoInvariant index result.2.2 := by
  simp only [rootLeaf, StateT.run] at supported
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [ite_eq_left admitted] at supported
    cases word with
    | literal value =>
      simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact held
    | atom =>
      rw [mem_support_bind_iff] at supported
      obtain ⟨actual, queried, final⟩ := supported
      simp only [support_pure, Set.mem_singleton_iff] at final
      subst result
      rw [support_map] at queried
      obtain ⟨memo, memoSupported, rfl⟩ := queried
      exact root_memo_invariant index _ before.2 held memo memoSupported
  · rw [ite_eq_right admitted] at supported
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

/-- Both actual root-state conditions compose at the same full root leaf result. -/
theorem root_leaf_state_invariant (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (before : State n source P KemSK)
    (held : RootStateInvariant index before) (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before)) :
    RootStateInvariant index result.2 :=
  ⟨root_leaf_atom_table hmac index request word before held.1 result supported,
    root_leaf_memo_invariant hmac index request word before held.2 result supported⟩

/-- An already selected memo forces a later selected leaf to use the SAME message and unchanged memo. -/
theorem root_leaf_selected_same_message (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : Word) (chosen : Message)
    (before : State n source P KemSK) (held : RootMemoInvariant index before.2)
    (present : before.2.1 chosen = some CellService.Handle.root)
    (result : Option CellService.Handle × State n source P KemSK)
    (supported : result ∈ support ((rootLeaf hmac index request word).run before))
    (selected : result.1 = some .root) :
    RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request = chosen ∧
      result.2.2 = before.2 := by
  obtain ⟨_, _, memoSupported⟩ := root_leaf_selected_origin hmac index request word before result supported selected
  exact root_memo_selected_same index chosen _ before.2 held present (.root, result.2.2) memoSupported rfl

/-- The actual observed root callback preserves the invariant without discarding its ordered observations. -/
theorem root_program_state_invariant (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant index before.2)
    (result : Bool × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((rootProgram hmac index query).run before)) :
    RootStateInvariant index result.2.2 := by
  simp only [rootProgram, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨⟨reply, reached⟩, queried, final⟩ := supported
  simp only [support_pure, Set.mem_singleton_iff] at final
  subst result
  exact root_leaf_state_invariant hmac index _ _ before.2 held (reply, reached) queried

/-- Arbitrary adaptive root work retains the complete reply/observations/Word while preserving the local invariant. -/
theorem root_programs_state_invariant (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (held : RootStateInvariant index before.2)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((simulateQ (rootProgram hmac index) work).run before)) :
    RootStateInvariant index result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact ih reply reached (root_program_state_invariant hmac index query before held (reply, reached) queried) result continued

/-- Literal cold initialization internally supplies the invariant to the same complete adaptive root program. -/
theorem root_programs_cold_invariant (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec A)
    (before : RegistrationNativeKemServerState.State n source × P)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support
      ((simulateQ (rootProgram hmac index) work).run ([], cold before))) :
    RootStateInvariant index result.2.2 :=
  root_programs_state_invariant hmac index work ([], cold before) (root_state_cold index before) result supported
/-- Exact actual root fields transport the local predicate without changing any other state coordinate. -/
theorem root_state_transport (index : Nat) (before after : State n source P KemSK)
    (held : RootStateInvariant index before) (roots : after.1.1.roots = before.1.1.roots)
    (memo : after.2 = before.2) : RootStateInvariant index after := by
  constructor
  · rw [roots]
    exact held.1
  · rw [memo]
    exact held.2

/-- Arbitrary real lower World effects retain both actual root fields. -/
theorem world_root_state_invariant (index : Nat) (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) :
    RootStateInvariant index result.2 := by
  simp only [worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact held

/-- Actual platform effects retain root state while keeping their real reached platform and replies. -/
theorem platform_root_state_invariant (index : Nat) (work : StateT P ProbComp A)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((platformWork work).run before)) :
    RootStateInvariant index result.2 := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact held

/-- The real provider changes its own pool/phase and preserves the actual root fields. -/
theorem provider_root_state_invariant (index : Nat)
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support (Component.provider work before)) :
    RootStateInvariant index result.2 := by
  obtain ⟨original, _, rfl⟩ := component_provider_supported work before result supported
  exact held

/-- Every exposed or unexposed routed query preserves root state on its SAME complete result. -/
theorem routed_root_state_invariant {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.routedKem setup selected pairs publicKey challenge exposed query).run before)) :
    RootStateInvariant index result.2 := by
  rcases query with (query | query)
  · cases query <;> exact provider_root_state_invariant index _ before held result supported
  · cases query with
    | inl query => exact provider_root_state_invariant index _ before held result supported
    | inr key =>
      cases exposed <;> exact provider_root_state_invariant index _ before held result supported

/-- Original masked World callbacks keep root fields while retaining actual lower World updates. -/
theorem world_query_root_state_invariant (index : Nat)
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries query).run before)) :
    RootStateInvariant index result.2 := by
  simp only [Component.World.maskedQueries, Component.finishNative, Component.World.queries,
    worldWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact held

/-- Local concrete callback preservation composes on the full adaptive service result/state. -/
theorem service_root_state_invariant {I : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (ServiceM n source P KemSK)) (index : Nat)
    (step : ∀ query before, RootStateInvariant index before → ∀ result,
      result ∈ support ((implementation query).run before) → RootStateInvariant index result.2)
    (work : OracleComp spec A) (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ implementation work).run before)) :
    RootStateInvariant index result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact ih reply reached (step query before held (reply, reached) queried) result continued

/-- All actual classical Beacon draws preserve root state without discarding or bounding any draw. -/
theorem beacon_coins_root_state_invariant (index : Nat) (work : ProbComp A)
    (before : State n source P KemSK) (held : RootStateInvariant index before)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ Component.BeaconFinish.beaconCoins work).run before)) :
    RootStateInvariant index result.2 := by
  apply service_root_state_invariant _ index _ work before held result supported
  intro query entering invariant returned returnedSupported
  exact world_query_root_state_invariant index (.inl query) entering invariant returned returnedSupported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootStateInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootStateInvariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_memo_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_memo_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_same_message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_same_message

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_cold_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_cold_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_root_state_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_root_state_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.RootStateInvariant excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_cold excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_memo_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_atom_table, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_memo_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_same_message includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_selected_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_memo_selected_same]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_leaf_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_program_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_cold_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_cold, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_programs_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_transport excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_root_state_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_root_state_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.component_provider_supported]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.routed_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.provider_root_state_invariant]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_root_state_invariant includes [support_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant includes [support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coins_root_state_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.service_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_query_root_state_invariant]
