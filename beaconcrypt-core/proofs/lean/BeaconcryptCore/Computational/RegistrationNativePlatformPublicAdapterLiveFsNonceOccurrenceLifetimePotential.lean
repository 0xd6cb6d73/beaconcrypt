-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBeaconLifetimeAllowance

/-! One potential combines the actual physical sender tables with the single directional Server and Beacon birth credits. Existing root/session/owner invariants are transported by the actual typed commands. The complete typed Build and Finish methods pay against that same potential, with no reset of the reached Word, observations or allocation counter. These invariants remain internal startup/controller obligations. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- The selected root has one shared directional birth budget in addition to its real current physical sender allowance. -/
noncomputable def lifetimeAllowance (direction : Direction) (ordinal selected : Nat) (before : State n source P KemSK) : Nat :=
  recordAllowance direction ordinal before.1.1.server.world.world + serverDirectionalRemaining direction before +
    beaconDirectionCredit direction * beaconOwnerCredit selected before.1.1.beacons

/-- These original local invariants are internally propagated by the actual controller, never requested of a final client. -/
def LifetimeInvariant (rootIndex : Nat) (before : State n source P KemSK) : Prop :=
  RootStateInvariant rootIndex before ∧ AtomSessionInvariant before ∧
    OwnerHandles before.1.1.beacons before.1.2.1.1.keys.length

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)

/-- Every actual typed command retains the complete conjunction at its SAME reached Word. -/
theorem typed_query_lifetime_invariant (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : LifetimeInvariant rootIndex before.2)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    LifetimeInvariant rootIndex result.2.2 :=
  ⟨typed_query_root_state_invariant cfg rootIndex exposed query before held.1 result supported,
    typed_query_atom_session_invariant cfg rootIndex exposed query before held.2.1 result supported,
    typed_query_owner_handles cfg rootIndex exposed query before held.2.2 result supported⟩

/-- No actual typed command replenishes the ONE shared Server birth credit, including repeated raw Accept. -/
theorem typed_query_server_remaining (direction : Direction) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    serverDirectionalRemaining direction result.2.2 ≤ serverDirectionalRemaining direction before.2 := by
  classical
  have remaining : serverBirthRemaining result.2.2 ≤ serverBirthRemaining before.2 := by
    by_cases closed : AtomSessionsClosed before.2
    · have afterClosed := typed_query_atom_sessions_closed cfg rootIndex exposed query before closed result supported
      rw [(server_birth_remaining_zero result.2.2).mpr afterClosed, (server_birth_remaining_zero before.2).mpr closed]
    · simpa only [serverBirthRemaining, ite_eq_right closed] using server_birth_remaining_le_one result.2.2
  cases direction with
  | serverToBeacon => simpa only [serverDirectionalRemaining, ite_true] using remaining
  | beaconToServer => exact Nat.le_refl _

/-- No actual typed command replenishes the ONE selected private-handle Beacon birth credit. -/
theorem typed_query_beacon_remaining (direction : Direction) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed query).run before)) :
    beaconDirectionCredit direction * beaconOwnerCredit cfg.selected result.2.2.1.1.beacons ≤
      beaconDirectionCredit direction * beaconOwnerCredit cfg.selected before.2.1.1.beacons :=
  Nat.mul_le_mul_left _ (beacon_owner_credit_advance cfg.selected before.2.1.1.beacons result.2.2.1.1.beacons
    (typed_query_owner_forward cfg rootIndex exposed query before result supported))

variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- The SAME actual compiled typed Build pays its seal charge and full remaining shared physical/lifetime allowance. -/
theorem compiled_typed_build_lifetime_payment (handle : Nat) (application : Option (Slice U8))
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (held : LifetimeInvariant rootIndex before.2)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.build handle application)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.build handle application))).run before))).run counter)) :
    (serverBuildFunding direction ordinal handle before.2).1 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤
      lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have paid := compiled_typed_build_shared_payment world stop direction ordinal cfg rootIndex exposed handle application
    before counter held.1 held.2.1 result supported
  have beacon := typed_query_beacon_remaining cfg rootIndex exposed direction (.inr (.build handle application)) before result.1 actual
  unfold lifetimeAllowance
  omega

/-- The SAME actual compiled typed Finish transfers physical potential against its single Beacon credit while Server credit cannot replenish. -/
theorem compiled_typed_finish_lifetime_payment (index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (held : LifetimeInvariant rootIndex before.2)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.finish index packet)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.finish index packet))).run before))).run counter)) :
    lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have paid := finish_observed_shared_birth_payment cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed direction ordinal
    rootIndex index before.2.1.2.1.1.keys.length packet before held.1 held.2.2 result.1 actual
  have server := typed_query_server_remaining cfg rootIndex exposed direction (.inr (.finish index packet)) before result.1 actual
  unfold lifetimeAllowance
  omega

/-- The complete typed Finish preserves its exact zero selected-seal bound at arbitrary entering observations and full Word. -/
theorem compiled_typed_finish_selected_seal_zero (index : Nat) (packet : Option registration.ResponsePacket)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.finish index packet))).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 :=
  compiled_finish_observed_selected_seal_zero cfg.setup.source world stop direction ordinal cfg.setup cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed rootIndex index packet before counter

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lifetimeAllowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lifetimeAllowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lifetimeAllowance excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.LifetimeInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.LifetimeInvariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.LifetimeInvariant excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_lifetime_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_lifetime_invariant

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_lifetime_invariant includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_root_state_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_atom_session_invariant, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_handles]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_atom_sessions_closed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_owner_forward]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_build_shared_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_observed_shared_birth_payment, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_selected_seal_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_finish_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_finish_observed_selected_seal_zero]
