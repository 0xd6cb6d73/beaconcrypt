-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceAcceptAllowance

/-! Each actual typed command receives its charge from the same entering Word. Initial Build and record sends spend the shared physical/lifetime allowance; all remaining commands retain it without a fresh per-call budget. Actual invariant transport remains internal to the controller induction. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable (direction : Direction) (ordinal : Nat)

/-- The selected sealing charge uses the actual live Build token or current physical sender, and is zero for every other typed command. -/
noncomputable def typedLifetimeCharge (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State n source P KemSK) : Nat :=
  match query with
  | .inr (.build handle _) => (serverBuildFunding direction ordinal handle before).1
  | .inr (.serverSend key plaintext) => recordQueryCharge direction ordinal (.inl (.inl (plaintext, key))) before
  | .inr (.serverRaw raw) => recordQueryCharge direction ordinal (.inl (.inr raw)) before
  | .inr (.beaconSend owner plaintext) => recordQueryCharge direction ordinal (.inr (owner, .inl plaintext)) before
  | .inr (.beaconRaw owner raw) => recordQueryCharge direction ordinal (.inr (owner, .inr raw)) before
  | _ => 0

private theorem build_charge_le_lifetime (rootIndex selected handle : Nat) (before : State n source P KemSK)
    (held : RootStateInvariant rootIndex before) :
    (serverBuildFunding direction ordinal handle before).1 ≤ lifetimeAllowance direction ordinal selected before := by
  have charge := server_build_charge_le_credit direction ordinal handle before
  by_cases empty : (serverBuildFunding direction ordinal handle before).2 = 0
  · rw [empty] at charge
    exact charge.trans (Nat.zero_le _)
  · obtain ⟨same, ready, found, selectedRoot⟩ := server_build_credit_source direction ordinal handle before empty
    subst direction
    have remaining := server_birth_remaining_selected_token rootIndex before held handle ready found selectedRoot
    have funding : (serverBuildFunding .serverToBeacon ordinal handle before).2 = 1 := by
      simp [serverBuildFunding, found, selectedRoot, birthRoleCredit]
    have bank : serverDirectionalRemaining .serverToBeacon before = 1 := by
      simp [serverDirectionalRemaining, remaining]
    unfold lifetimeAllowance
    omega

private theorem record_charge_lifetime (selected : Nat) (query : PqxdhRecordLiftInterface.RecordQuery) (before : State n source P KemSK) :
    recordQueryCharge direction ordinal query before ≤ lifetimeAllowance direction ordinal selected before := by
  have within := record_query_charge_le direction ordinal query before
  unfold lifetimeAllowance
  omega

/-- Every actual command charge fits the SAME entering shared potential; selected Build origin is derived from the internal root invariant. -/
theorem typed_lifetime_charge_le (rootIndex selected : Nat) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : State n source P KemSK) (held : LifetimeInvariant rootIndex before) :
    typedLifetimeCharge direction ordinal query before ≤ lifetimeAllowance direction ordinal selected before := by
  rcases query with query | query
  · exact Nat.zero_le _
  · cases query with
    | create edPin mlPin keyId | bundle owner | accept packet | finish owner packet | hmac key message | hash bytes => exact Nat.zero_le _
    | build handle application => exact build_charge_le_lifetime direction ordinal rootIndex selected handle before held.1
    | serverSend key plaintext => exact record_charge_lifetime direction ordinal selected (.inl (.inl (plaintext, key))) before
    | serverRaw raw => exact record_charge_lifetime direction ordinal selected (.inl (.inr raw)) before
    | beaconSend owner plaintext => exact record_charge_lifetime direction ordinal selected (.inr (owner, .inl plaintext)) before
    | beaconRaw owner raw => exact record_charge_lifetime direction ordinal selected (.inr (owner, .inr raw)) before

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool) (world : CellService.World) (stop : Direction → Nat)

section
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept

/-- All twelve original typed cases have their exact entering-state selected sealing cap, with full observations and source counter retained. -/
theorem compiled_typed_lifetime_charge_bound (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (typedLifetimeCharge direction ordinal query before.2) := by
  rcases query with query | query
  · change ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.liftObserved (Component.BeaconFinish.beaconCoins query)).run before))).run counter).IsQueryBoundP _ 0
    simp only [Component.Commands.lift_observed_run, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
    exact compiled_world_selected_seal_zero direction ordinal cfg.setup.source world stop (.inl query) before.2 counter
  · cases query with
    | create edPin mlPin keyId =>
      exact compiled_typed_create_selected_seal_zero (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) edPin mlPin keyId before counter
    | bundle owner =>
      exact compiled_typed_bundle_selected_seal_zero (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) owner before counter
    | accept packet =>
      exact compiled_typed_accept_selected_seal_zero (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) packet before counter
    | build handle application =>
      exact compiled_typed_build_birth_bound (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) handle application before counter
    | finish owner packet =>
      exact compiled_typed_finish_selected_seal_zero (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) owner packet before counter
    | hmac key message =>
      change ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        (pure (cfg.setup.hmac.eval key message, before)))).run counter).IsQueryBoundP _ 0
      simp only [simulateQ_pure, StateT.run_pure]
      exact isQueryBoundP_pure _ _ _
    | hash bytes =>
      change ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((Component.Commands.liftObserved (Component.World.maskedQueries (.inr (.hash bytes)))).run before))).run counter).IsQueryBoundP _ 0
      simp only [Component.Commands.lift_observed_run, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
      exact compiled_world_selected_seal_zero direction ordinal cfg.setup.source world stop (.inr (.hash bytes)) before.2 counter
    | serverSend key plaintext =>
      exact compiled_typed_record_charge_bound cfg rootIndex exposed world stop direction ordinal (.inl (.inl (plaintext, key))) before counter
    | serverRaw raw =>
      exact compiled_typed_record_charge_bound cfg rootIndex exposed world stop direction ordinal (.inl (.inr raw)) before counter
    | beaconSend owner plaintext =>
      exact compiled_typed_record_charge_bound cfg rootIndex exposed world stop direction ordinal (.inr (owner, .inl plaintext)) before counter
    | beaconRaw owner raw =>
      exact compiled_typed_record_charge_bound cfg rootIndex exposed world stop direction ordinal (.inr (owner, .inr raw)) before counter

/-- Every SAME actual compiled typed result pays its selected charge and entire reached potential from one entering shared budget. -/
theorem compiled_typed_lifetime_payment (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (held : LifetimeInvariant rootIndex before.2)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed query).run before))).run counter)) :
    typedLifetimeCharge direction ordinal query before.2 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤
      lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have server := typed_query_server_remaining cfg rootIndex exposed direction query before result.1 actual
  have beacon := typed_query_beacon_remaining cfg rootIndex exposed direction query before result.1 actual
  rcases query with query | query
  · have paid : recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
      change result.1 ∈ support ((Component.Commands.liftObserved (Component.BeaconFinish.beaconCoins query)).run before) at actual
      simp only [Component.Commands.lift_observed_run, support_map] at actual
      obtain ⟨raw, entered, equal⟩ := actual
      have paid := beacon_coin_allowance direction ordinal query before.2 raw entered
      have same := congrArg (fun value => value.2.2) equal
      rw [← same]
      exact paid
    change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
    unfold lifetimeAllowance
    omega
  · cases query with
    | create edPin mlPin keyId =>
      change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
      rw [Nat.zero_add]
      exact compiled_typed_create_lifetime_payment (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) edPin mlPin keyId before counter result supported
    | bundle owner =>
      change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
      rw [Nat.zero_add]
      exact compiled_typed_bundle_lifetime_payment (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) owner before counter result supported
    | accept packet =>
      change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
      rw [Nat.zero_add]
      exact compiled_typed_accept_lifetime_payment (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) packet before counter result supported
    | build handle application =>
      exact compiled_typed_build_lifetime_payment (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) handle application before counter held result supported
    | finish owner packet =>
      change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
      rw [Nat.zero_add]
      exact compiled_typed_finish_lifetime_payment (direction := direction) (ordinal := ordinal)
        (cfg := cfg) (rootIndex := rootIndex) (exposed := exposed) (world := world) (stop := stop) owner packet before counter held result supported
    | hmac key message =>
      change result.1 ∈ support (pure (cfg.setup.hmac.eval key message, before)) at actual
      rw [support_pure, Set.mem_singleton_iff] at actual
      have same := congrArg (fun value => value.2.2) actual
      change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
      rw [same, Nat.zero_add]
    | hash bytes =>
      have paid : recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.2.1.1.server.world.world := by
        change result.1 ∈ support ((Component.Commands.liftObserved (Component.World.maskedQueries (.inr (.hash bytes)))).run before) at actual
        simp only [Component.Commands.lift_observed_run, support_map] at actual
        obtain ⟨raw, entered, equal⟩ := actual
        have paid := administrative_world_allowance direction ordinal (.inr (.hash bytes)) rfl before.2 raw entered
        have same := congrArg (fun value => value.2.2) equal
        rw [← same]
        exact paid
      change 0 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ _
      unfold lifetimeAllowance
      omega
    | serverSend key plaintext =>
      exact compiled_typed_record_lifetime_payment cfg rootIndex exposed world stop direction ordinal (.inl (.inl (plaintext, key))) before counter result supported
    | serverRaw raw =>
      exact compiled_typed_record_lifetime_payment cfg rootIndex exposed world stop direction ordinal (.inl (.inr raw)) before counter result supported
    | beaconSend owner plaintext =>
      exact compiled_typed_record_lifetime_payment cfg rootIndex exposed world stop direction ordinal (.inr (owner, .inl plaintext)) before counter result supported
    | beaconRaw owner raw =>
      exact compiled_typed_record_lifetime_payment cfg rootIndex exposed world stop direction ordinal (.inr (owner, .inr raw)) before counter result supported

/-- The SAME actual compiled command retains the complete local invariant, internally supplied later by cold/controller composition. -/
theorem compiled_typed_lifetime_invariant (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (held : LifetimeInvariant rootIndex before.2)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed query).run before))).run counter)) :
    LifetimeInvariant rootIndex result.1.2.2 :=
  typed_query_lifetime_invariant cfg rootIndex exposed query before held result.1
    (compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported)

end

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typedLifetimeCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typedLifetimeCharge

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typedLifetimeCharge excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_lifetime_charge_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_lifetime_charge_le

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_lifetime_charge_le includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.server_birth_remaining_selected_token, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_query_charge_le]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_charge_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_charge_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_charge_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_birth_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_charge_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_accept_selected_seal_zero]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_lifetime_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_lifetime_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_lifetime_payment]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_lifetime_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_lifetime_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_forward_support]
