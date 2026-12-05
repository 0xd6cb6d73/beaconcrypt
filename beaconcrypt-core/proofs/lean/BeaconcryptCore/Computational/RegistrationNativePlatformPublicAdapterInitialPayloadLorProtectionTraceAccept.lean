-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix
import BeaconcryptCore.Computational.RegistrationNativeCanonicalReceipt
/-! Broad eligibility and the actual frozen public picker identify the canonical source accept, before any successful challenge response or installation. The first accepted bytes, actual parser and parsed-call ordinal are derived from the complete current ledger. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ designationPrefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target)

/-- The challenged accepted token has its own canonical parsed source receipt even when its Build later fails. -/
theorem frozen_accept {A S : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S ProbComp))
    (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : S) (result : (A × Monitor) × (RegistrationNativeLedger.State × S))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto wire serverKid bounds typed .P (compile bit work {}) before))
    (target : PublicTarget) (stored : result.1.2.selected = some target)
    (eligible : PublicJ crypto (RegistrationNativeWire.ledgerCodec wire) target)
    (budget : PqxdhDeploymentInterface.Budget) (t : Target budget)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick crypto wire budget target = some t) :
    RegistrationNativeParsedTargetCanonical.AcceptedAt wire result.2.1.transcript target.session t.1.val := by
  obtain ⟨_present, candidate, _keys, _owner, candidateAt, _verified, _ownerBound, _published⟩ := eligible
  obtain ⟨raw, accepted, parsedCandidate⟩ := Option.bind_eq_some_iff.mp candidateAt
  obtain ⟨packet, decoded⟩ := RegistrationNativeParsedTarget.candidate_parsed wire raw candidate parsedCandidate
  have original := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.accepted
    crypto wire serverKid bounds typed bit work before result supported target stored raw accepted
  have consistent := RegistrationNativeFullCompiler.ledger_projection crypto wire serverKid bounds typed .P (compile bit work {}) before result supported
  have ordinal := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTracePrefix.frozen_ordinal
    crypto wire serverKid bounds typed bit work before result supported target stored budget t picked
  rw [consistent, RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal_native] at ordinal
  obtain ⟨⟨parsed, firstRaw⟩, first, counted⟩ := Option.map_eq_some_iff.mp ordinal
  change parsed = t.1.val at counted
  subst parsed
  have payload := RegistrationNativePublicObservation.first_acceptOf wire target.session result.2.1.transcript
  rw [first] at payload
  rw [consistent] at original
  have equal : firstRaw = raw := Option.some.inj (payload.trans original)
  subst firstRaw
  exact RegistrationNativeCanonicalReceipt.first_receipt wire target.session t.1.val result.2.1.transcript raw first
    (Option.isSome_iff_exists.mpr ⟨packet, decoded⟩)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept.frozen_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept.frozen_accept
