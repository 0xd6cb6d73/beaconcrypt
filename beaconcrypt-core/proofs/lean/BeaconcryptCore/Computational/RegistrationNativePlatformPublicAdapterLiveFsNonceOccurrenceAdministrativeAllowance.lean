-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceLifetimeRecords

/-! Administrative World effects retain physical sender allowance even when they append an inactive owner or advance an inactive phase. The actual charged record, original uniform draws/hash and current native rejoin remain intact. Installation is handled separately by the existing birth-payment laws; no whole-table frame is asserted for allocation. -/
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
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
variable (direction : Direction) (ordinal : Nat)

/-- The actual administrative branches include allocation and phase advance; kernel installation has its own payment law. -/
def administrativeEffect : (EnvEffects n).Domain → Bool
  | .inr (.installServer _ _ _) => false
  | .inr (.installBeacon _ _ _) => false
  | _ => true

private theorem capability_administrative_allowance (query : (CapabilitySpec n).Domain)
    (allowed : administrativeEffect (.inr query) = true) (before : RecordState n)
    (result : (CapabilitySpec n).Range query × RecordState n)
    (supported : result ∈ support ((capability query).run before)) :
    recordAllowance direction ordinal result.2 ≤ recordAllowance direction ordinal before := by
  cases query with
  | peerPresent keyId | ownerPresent owner =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | appendOwner keyId pin phase =>
    simp only [capability, StateT.run, support_pure, Set.mem_singleton_iff] at supported
    subst result
    simp only [recordAllowance, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, phaseAllowance, Nat.add_zero]
    exact Nat.le_refl _
  | advanceOwner owner phase =>
    cases found : before.owners[owner]? with
    | none =>
      simp only [capability, StateT.run, found, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact Nat.le_refl _
    | some previous => cases previous with
      | established metadata kernel =>
        simp only [capability, StateT.run, found, support_pure, Set.mem_singleton_iff] at supported
        subst result
        exact Nat.le_refl _
      | inactive oldPhase =>
        by_cases legal : PqxdhRecordLiftWorld.LegalAdvance oldPhase phase
        · simp only [capability, StateT.run, found, ite_eq_left legal, support_pure, Set.mem_singleton_iff] at supported
          subst result
          have paid := phase_allowance_set direction ordinal before.owners owner (.inactive oldPhase) (.inactive phase) 0 found (by rfl)
          simp only [Nat.zero_add] at paid
          unfold recordAllowance
          exact Nat.add_le_add_left paid _
        · simp only [capability, StateT.run, found, ite_eq_right legal, support_pure, Set.mem_singleton_iff] at supported
          subst result
          exact Nat.le_refl _
  | hash bytes =>
    simp only [capability, StateT.run, publicHash, bind_pure_comp, support_map] at supported
    obtain ⟨actual, _, rfl⟩ := supported
    exact Nat.le_refl _
  | installServer keyId binding ref => cases allowed
  | installBeacon owner shell ref => cases allowed

/-- Actual charged administrative effects preserve allowance, including original uniform and hash effects and inactive allocation. -/
theorem administrative_effect_allowance (query : (EnvEffects n).Domain)
    (allowed : administrativeEffect query = true) (before : RecordState n)
    (result : (EnvEffects n).Range query × RecordState n)
    (supported : result ∈ support ((effects query).run before)) :
    recordAllowance direction ordinal result.2 ≤ recordAllowance direction ordinal before := by
  cases query with
  | inl coin =>
    simp only [effects, sampled, StateT.run, bind_pure_comp, support_map] at supported
    obtain ⟨actual, _, rfl⟩ := supported
    exact Nat.le_refl _
  | inr request =>
    exact capability_administrative_allowance direction ordinal request allowed
      (chargeKind (effectKind (.inr request)) before) result supported

/-- The local lower-record allowance lifts to the SAME actual World work result and current native rejoin. -/
theorem world_work_allowance (work : StateT (RecordState n) (OracleComp ServiceSpec) A)
    (before : State n source P KemSK)
    (payment : ∀ actual, actual ∈ support (work.run before.1.1.server.world.world) →
      recordAllowance direction ordinal actual.2 ≤ recordAllowance direction ordinal before.1.1.server.world.world)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((worldWork work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  rw [world_work_run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact payment actual entered

/-- The literal masked World callback supplies its administrative allowance internally, without a table-alignment premise. -/
theorem administrative_world_allowance (query : (EnvEffects n).Domain) (allowed : administrativeEffect query = true)
    (before : State n source P KemSK) (result : (EnvEffects n).Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries query).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  change result ∈ support ((fun actual => (actual.1, ((maskNative actual.2.1.1, actual.2.1.2), actual.2.2))) <$>
    (worldWork (effects query)).run before) at supported
  rw [support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact world_work_allowance direction ordinal (effects query) before
    (fun raw queried => administrative_effect_allowance direction ordinal query allowed before.1.1.server.world.world raw queried)
    actual entered

/-- Every actual World callback has zero selected sealing queries; original hash and uniform queries are retained. -/
theorem compiled_world_selected_seal_zero
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (query : (EnvEffects n).Domain) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Component.World.maskedQueries query).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  apply compiled_service_selected_class_bound
  have bounded := RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound .seal query before
  simpa only [ite_self] using bounded

/-- Actual Beacon coin queries retain physical allowance through the original counted draw and native mask. -/
theorem beacon_coin_allowance (query : unifSpec.Domain) (before : State n source P KemSK)
    (result : unifSpec.Range query × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconFinish.beaconCoins query).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world :=
  administrative_world_allowance direction ordinal (.inl query) rfl before result supported

/-- Actual platform callbacks retain the reached platform state and all original draws, without changing physical sender allowance. -/
theorem platform_work_allowance (work : StateT P ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK) (supported : result ∈ support ((platformWork work).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  simp only [platformWork, nativeWork, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _, rfl⟩ := supported
  exact Nat.le_refl _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrativeEffect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrativeEffect

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrativeEffect excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_effect_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_effect_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_effect_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.phase_allowance_set]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_work_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_work_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_work_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.world_work_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_world_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_world_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_world_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_effect_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.world_work_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_world_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_world_selected_seal_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_world_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.world_class_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coin_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coin_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_coin_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_world_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_work_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_work_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.platform_work_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork]
