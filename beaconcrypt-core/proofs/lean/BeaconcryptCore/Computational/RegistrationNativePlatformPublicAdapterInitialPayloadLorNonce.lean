-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotDraws
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullOutputValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateSlotAfter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupBadMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
/-! The actual unfiltered and checked initial-payload slot games are close by the accepted concrete recovery loss. This assembles the genuine event bound with the existing nonce fundamental lemma, for every bit, target, slot and output event. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open AdaptiveCtxDynamicKnownKeys (SourceState initialSource)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterHybridArithmetic (Close)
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






/-- Exact accepted nonce loss: twice the same existing G3 recovery loss at the original native adversary, independent of selected slot and output event. -/
noncomputable def nonceLoss : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.recoveryLoss
    setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds bit adversary previous budget t

/-- The genuine unfiltered and checked slot games are close by the concrete accepted recovery loss for every public event. -/
theorem nonce_bound
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (event : PublicResult A → Bool) :
    Close (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s event] {true})
    (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s event] {true})
    (nonceLoss setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary previous budget t) := by
  simpa only [nonceLoss] using
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s event).mono
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_bound
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s bounded converted length)


/-- The exact target-event instance required by the left-or-right skeleton, retaining its original decision client and event-free loss. -/
theorem nonce_bound_decision
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    Close (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)] {true})
    (𝒟[RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)] {true})
    (nonceLoss setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds bit adversary previous budget t) := by
  simpa only [nonceLoss] using
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap_decision
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s guess w).mono
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_decision_bound
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer placeholder bounds bit adversary previous budget t s bounded converted length guess w)


#guard_full_output_values nonce_bound includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_bound,
  RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.mono]
#guard_full_output_values nonce_bound_decision includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.nonce_gap_decision,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidate.bad_decision_bound,
  RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.mono]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonceLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonceLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonce_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonce_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonce_bound_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonce_bound_decision
