-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceLifetimePotential

/-! All four public record commands retain their exact actual routing and selected-seal charge. The same returned Word pays that charge plus the shared physical/lifetime potential; native owner aliases need no alignment premise, and lower receive/send/publication effects remain actual. -/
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
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}

/-- The four original public record commands preserve their exact arguments and public owner addresses. -/
def recordTypedCommand : RecordQuery → RegistrationNativeRawAdapter.TypedSpec.Domain
  | .inl (.inl input) => .inr (.serverSend input.2 input.1)
  | .inl (.inr raw) => .inr (.serverRaw raw)
  | .inr (owner, .inl plaintext) => .inr (.beaconSend owner plaintext)
  | .inr (owner, .inr raw) => .inr (.beaconRaw owner raw)

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private theorem lifted_record_paid (query : RecordQuery)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : ((RecordSpec .O).Range query × (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.liftObserved (Component.Records.recordQueries cfg.reserveFrame cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query)).run before))).run counter)) :
    recordQueryCharge direction ordinal query before.2 + recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  simp only [Component.Commands.lift_observed_run, simulateQ_map, StateT.run_map, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact compiled_record_queries_paid cfg.setup.source world stop direction ordinal cfg.reserveFrame cfg.route
    (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before.2 counter actual entered

/-- Each complete actual typed record command has its current public-route selected-seal charge bound. -/
theorem compiled_typed_record_charge_bound (query : RecordQuery)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (recordTypedCommand query)).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordQueryCharge direction ordinal query before.2) := by
  have lifted : ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.liftObserved (Component.Records.recordQueries cfg.reserveFrame cfg.route
        (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query)).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) (recordQueryCharge direction ordinal query before.2) := by
    simp only [Component.Commands.lift_observed_run, simulateQ_map, StateT.run_map, isQueryBoundP_map_iff]
    exact compiled_record_queries_bound cfg.setup.source world stop direction ordinal cfg.reserveFrame cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead query before.2 counter
  rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩) <;> exact lifted

/-- The SAME actual typed record result pays both its selected seals and full remaining shared physical/lifetime allowance. -/
theorem compiled_typed_record_lifetime_payment (query : RecordQuery)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (recordTypedCommand query) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (recordTypedCommand query)).run before))).run counter)) :
    recordQueryCharge direction ordinal query before.2 + lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤
      lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have server := typed_query_server_remaining cfg rootIndex exposed direction (recordTypedCommand query) before result.1 actual
  have beacon := typed_query_beacon_remaining cfg rootIndex exposed direction (recordTypedCommand query) before result.1 actual
  have paid : recordQueryCharge direction ordinal query before.2 + recordAllowance direction ordinal result.1.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
    rcases query with ((input | raw) | ⟨owner, (plain | raw)⟩)
    · exact lifted_record_paid cfg world stop direction ordinal (.inl (.inl input)) before counter result supported
    · exact lifted_record_paid cfg world stop direction ordinal (.inl (.inr raw)) before counter result supported
    · exact lifted_record_paid cfg world stop direction ordinal (.inr (owner, .inl plain)) before counter result supported
    · exact lifted_record_paid cfg world stop direction ordinal (.inr (owner, .inr raw)) before counter result supported
  unfold lifetimeAllowance
  omega

/-- Actual public record charge fits inside the SAME entering combined potential. -/
theorem record_charge_le_lifetime (query : RecordQuery) (before : State n source P KemSK) :
    recordQueryCharge direction ordinal query before ≤ lifetimeAllowance direction ordinal cfg.selected before := by
  have within := record_query_charge_le direction ordinal query before
  unfold lifetimeAllowance
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordTypedCommand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordTypedCommand

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.recordTypedCommand excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_charge_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_charge_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_charge_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_record_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_record_queries_paid, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_charge_le_lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_charge_le_lifetime

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_charge_le_lifetime includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_query_charge_le]
