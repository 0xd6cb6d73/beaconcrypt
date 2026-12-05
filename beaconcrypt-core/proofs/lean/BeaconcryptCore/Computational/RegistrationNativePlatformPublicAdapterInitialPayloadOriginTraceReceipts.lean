-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection
import BeaconcryptCore.Computational.RegistrationNativePrekeyEvents
/-! Every captured initial target receipt belongs to the exact original complete native ledger. Its first bundle, successful Accept input and broad identity/PQ publication relation survive arbitrary later callbacks. These are internally derived source receipt facts, including failed Build paths; no caller transcript equality or successful Finish is required. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget designationPrefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection (legacyEntry)
variable {A S : Type}
variable (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKid : U64)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT S ProbComp))
variable (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
variable (before : S) (result : (A × Monitor) × (RegistrationNativeLedger.State × S))
variable (supported : result ∈ support (RegistrationNativeFullCompiler.run crypto wire serverKid bounds typed .P (compile bit work {}) before))
include supported
local notation "codec" => RegistrationNativeWire.ledgerCodec wire

/-- The actual selected public prefix is the beginning of the original complete native designation transcript. -/
theorem selected (target : PublicTarget) (stored : result.1.2.selected = some target) :
    ∃ suffix, result.2.1.ledger.transcript.filterMap legacyEntry = designationPrefix target.before ++ suffix := by
  have invariant := RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceNative.native
    crypto serverKid bounds wire typed bit work before result supported
  obtain ⟨suffix, matched⟩ := invariant.2 target stored
  have consistent := RegistrationNativeFullCompiler.ledger_projection crypto wire serverKid bounds typed .P
    (compile bit work {}) before result supported
  refine ⟨suffix, ?_⟩
  rw [consistent, ← RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.entries_erase]
  exact matched

/-- Every original accepted raw input in the selected prefix remains the same first original Accept entry. -/
theorem accepted (target : PublicTarget) (stored : result.1.2.selected = some target) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.acceptOf (designationPrefix target.before) target.session = some raw) :
    PqxdhDeploymentTranscript.acceptOf result.2.1.ledger.transcript target.session = some raw := by
  obtain ⟨suffix, matched⟩ := selected crypto wire serverKid bounds typed bit work before result supported target stored
  have reached := RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.accept_append
    (designationPrefix target.before) suffix target.session raw found
  rw [← matched, RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.accept] at reached
  exact reached

/-- Every original successful bundle in the selected prefix remains the same first native publication. -/
theorem bundled (target : PublicTarget) (stored : result.1.2.selected = some target) (index : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf (designationPrefix target.before) index = some raw) :
    PqxdhDeploymentTranscript.bundleOf result.2.1.ledger.transcript index = some raw := by
  obtain ⟨suffix, matched⟩ := selected crypto wire serverKid bounds typed bit work before result supported target stored
  have reached := RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.bundle_append
    (designationPrefix target.before) suffix index raw found
  rw [← matched, RegistrationNativePlatformPublicAdapterInitialPayloadOriginProjection.bundle] at reached
  exact reached

/-- The unchanged broad accepted identity/PQ publication relation is retained on the original complete native ledger. -/
theorem published (target : PublicTarget) (stored : result.1.2.selected = some target)
    (candidate : PqxdhEd25519EufCma.Phase1Candidate) (pqKey : PqxdhKemIndCca.MlKem768PublicKey) (index : Nat)
    (found : PqxdhDeploymentTranscript.Publishes codec (designationPrefix target.before) candidate pqKey index) :
    PqxdhDeploymentTranscript.Publishes codec result.2.1.ledger.transcript candidate pqKey index := by
  obtain ⟨packet, receipted, identity, pq⟩ := found
  obtain ⟨raw, bundledAt, decoded⟩ := Option.bind_eq_some_iff.mp receipted
  have original := bundled crypto wire serverKid bounds typed bit work before result supported target stored index raw bundledAt
  refine ⟨packet, ?_, identity, pq⟩
  rw [original, Option.bind_some]
  exact decoded

/-- The public published prekey uses the exact same original bundle bytes in both views. -/
theorem published_prekey (target : PublicTarget) (stored : result.1.2.selected = some target) (index : Nat) (raw : Pqxdh.Bytes)
    (found : PqxdhDeploymentTranscript.bundleOf (designationPrefix target.before) index = some raw) :
    RegistrationNativePrekeyEvents.publishedAt codec (designationPrefix target.before) index =
      RegistrationNativePrekeyEvents.publishedAt codec result.2.1.ledger.transcript index := by
  have original := bundled crypto wire serverKid bounds typed bit work before result supported target stored index raw found
  simp only [RegistrationNativePrekeyEvents.publishedAt, found, original]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.selected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.accepted
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.bundled
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published_prekey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts.published_prekey
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceReceipts
