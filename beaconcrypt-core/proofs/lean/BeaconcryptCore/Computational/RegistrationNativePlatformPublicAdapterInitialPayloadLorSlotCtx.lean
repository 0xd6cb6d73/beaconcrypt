-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap
/-! The actual checked per-slot initial-payload source is compared with the full-output random CTX view using internally derived source-tree bounds. Nonce recovery, endpoint fairness and the global telescope remain separate. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient (decision)
section Client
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

/-- The concrete per-slot CTX loss uses a conservative extra startup hash and the actual Build-plus-Finish allowance for seals and raw openings. -/
noncomputable def ctxLoss (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) : ℝ≥0∞ :=
  if budget.cap 4 + budget.cap 5 < 2 ^ 96 then
    RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.loss
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto fallback
      (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w)
      (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget + 1)
      (budget.cap 4 + budget.cap 5)
  else ⊤

/-- The checked source game of the actual per-slot decision client satisfies the existing full-output CTX loss; no source equality or client query bound is supplied by the caller. -/
theorem ctx_hop
    (bounded : ∀ information, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary information))
    (qGenerate qSign : Nat) (generation : source.generate.IsTotalQueryBound qGenerate)
    (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
    (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked
      setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) guess budget t w bit)).boolDistance
      (AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
        (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w)))) ≤
      ctxLoss setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s fallback guess w := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_decision]
  apply RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy_le_ite
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto fallback
    (decision setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s guess w)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget + 1)
    (budget.cap 4 + budget.cap 5) (budget.cap 4 + budget.cap 5)
  · simpa only [decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s bounded qGenerate qSign generation signing
  · simpa only [decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s bounded
  · simpa only [decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw
        setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer placeholder bounds bit adversary previous budget t s bounded

#guard_full_output_values ctx_hop includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_decision,
  RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy_le_ite,
  AdaptiveCtxFullOutputValidation.validationReduction,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw]

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctxLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctxLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctx_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctx_hop
