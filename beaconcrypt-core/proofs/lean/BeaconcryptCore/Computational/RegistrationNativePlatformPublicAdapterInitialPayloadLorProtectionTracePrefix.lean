-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPick
/-! The actual frozen pre-Build public target supplies the same parsed-accept coordinate in the complete source ledger, even when the challenge Build later fails. Only unrelated designation entries are omitted; every parsed/rejected accept remains counted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix
open PqxdhDeploymentInterface (Entry)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (returns parses ordinalFrom parsedOrdinal)
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection (legacyEntry)

/-- Once a prefix names an accept, later callbacks cannot change its parsed ordinal. -/
theorem ordinal_append (wire : RegistrationNativeWire.Wire) (session parsed ordinal : Nat)
    (first rest : List Entry) (found : ordinalFrom wire session parsed first = some ordinal) :
    ordinalFrom wire session parsed (first ++ rest) = some ordinal := by
  induction first generalizing parsed with
  | nil => simp [ordinalFrom] at found
  | cons entry first ih =>
    cases hit : returns session entry with
    | false =>
      simp [ordinalFrom, hit] at found ⊢
      exact ih _ found
    | true => simpa [ordinalFrom, hit] using found

private theorem omitted (wire : RegistrationNativeWire.Wire) (session : Nat) (entry : Entry)
    (dropped : legacyEntry entry = none) : returns session entry = false ∧ parses wire entry = false := by
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · exact ⟨rfl,rfl⟩
  · cases command <;> try exact ⟨rfl,rfl⟩
    all_goals cases dropped
  · exact ⟨rfl,rfl⟩
private theorem kept (entry actual : Entry) (found : legacyEntry entry = some actual) : actual = entry := by
  rcases entry with ⟨((coin | command) | secrecy), reply⟩
  · cases found
  · cases command <;> cases found <;> rfl
  · cases found

/-- Dropping nondesignation entries preserves the scanner, including parsed accepts that were refused. -/
theorem ordinal_filter (wire : RegistrationNativeWire.Wire) (session parsed : Nat) (transcript : List Entry) :
    ordinalFrom wire session parsed (transcript.filterMap legacyEntry) = ordinalFrom wire session parsed transcript := by
  induction transcript generalizing parsed with
  | nil => rfl
  | cons entry rest ih =>
    cases found : legacyEntry entry with
    | none =>
      obtain ⟨noReturn,noParse⟩ := omitted wire session entry found
      simpa [List.filterMap_cons, found, ordinalFrom, noReturn, noParse] using ih parsed
    | some actual =>
      have same := kept entry actual found
      subst actual
      cases hit : returns session entry <;> simp [found, ordinalFrom, hit, ih]

open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget designationPrefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target)

/-- The picked accept coordinate comes from the actual complete native ledger, independently of successful response publication. -/
theorem frozen_ordinal {A S : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S ProbComp))
    (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : S) (result : (A × Monitor) × (RegistrationNativeLedger.State × S))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto wire serverKid bounds typed .P (compile bit work {}) before))
    (target : PublicTarget) (stored : result.1.2.selected = some target)
    (budget : PqxdhDeploymentInterface.Budget) (t : Target budget)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick crypto wire budget target = some t) :
    parsedOrdinal wire result.2.1.ledger.transcript target.session = some t.1.val := by
  obtain ⟨suffix, matched⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.selected
    crypto wire serverKid bounds typed bit work before result supported target stored
  have ordinal := ((RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_eq_some crypto wire budget target t).mp picked).2
  have appended := ordinal_append wire target.session 0 t.1.val (designationPrefix target.before) suffix ordinal
  rw [← matched, ordinal_filter] at appended
  exact appended
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.ordinal_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.ordinal_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.ordinal_filter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.ordinal_filter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.frozen_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.frozen_ordinal
