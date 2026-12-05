-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullOutputValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
/-! The genuine original initial-payload per-slot nonce-reuse event is bounded by twice the same existing suffix-key recovery loss for the concrete original native adversary. Actual typed occurrences, moved-token credit, current AD hash and complete startup/source/table transport are derived internally. Every bit, target and selected slot is covered, including native failures. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (knownOf)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderTables (KeyTable NonceTable join)
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (placeholder : ratchet.RatchetMaterial) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget) (s : Slot budget)





/-- The concrete existing recovery adversary is the actual initial-payload native compiler. Its loss is charged twice, once for known repetition and once for the original hidden/known audit. -/
noncomputable def recoveryLoss : ℝ≥0∞ :=
  2 * RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId t.1.val
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds .P
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary) budget t.2 previous

private theorem public_source :
    (do
      let p ← RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.publicAfter
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds bit adversary previous budget t p materials) =
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game
      setup checks wire route source ensureInit identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds .P (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
      budget t.2 previous := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.publicAfter,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game,bind_assoc,pure_bind]


/-- For every bit, accept/owner target and selected initial-key slot, the genuine original unfiltered nonce event costs at most twice the same existing concrete recovery loss. The full original fourteen-coordinate adversary budget supplies the native budget internally. -/
theorem bad_bound
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s ≤
    recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary previous budget t := by
  have sourceBound := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_le_public
    setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer placeholder bounds bit adversary previous budget t s converted length
  rw [public_source] at sourceBound
  have paid := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game_bound
    setup checks wire route source ensureInit identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds .P (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.nativeAdversary bit adversary)
    budget (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_bound bit adversary budget bounded) t.2 previous
  simpa only [recoveryLoss,RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad,prEvent_bind_eq_tsum,prEvent_map] using sourceBound.trans paid


/-- The same loss bounds the actual decision client's genuine flag for every guess and event side, since an output observation leaves that flag unchanged. -/
theorem bad_decision_bound
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    Pr{let result ← ($ᵗ CtxRomAuth.CtxKey >>= fun key => (simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer placeholder bounds bit adversary previous budget t s guess w)).run (initialSource,false))}[result.2.2 = true] ≤
    recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary previous budget t := by
  simpa only [← (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad_decision
    setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer placeholder bounds bit adversary previous budget t s guess w)] using
    bad_bound setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s bounded converted length


#guard_full_output_values bad_bound includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_le_public,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws.bad_uniform,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter.flag_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_clear,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.startup_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.hidden_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown.known_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit.audit_source,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized.repeat_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOccurrences.initialized,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.repeat_logged,
  RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra.repeat_literal,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCreditSupport.query_credit,
  RegistrationNativePlatformSecretWordAtomServerCredit.query_credit,
  RegistrationNativePlatformSecretWordBuildControl.build,
  RegistrationNativePlatformServerRestrictedService.adHash,
  RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.compile_bound]

#guard_full_output_values bad_decision_bound includes [
  bad_bound,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.bad_decision]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.recoveryLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.recoveryLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_decision_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_decision_bound
