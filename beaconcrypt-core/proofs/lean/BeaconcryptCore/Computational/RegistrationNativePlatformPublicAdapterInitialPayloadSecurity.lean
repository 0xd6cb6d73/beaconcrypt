-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy
/-! Final initial-payload left-or-right endpoint of the actual public adapter. The two endpoint quantities are the winning and eligibility probabilities of the existing centered initial-payload experiment (`InitialPayloadExperiment.guessingGame` and `eligibleGame`, run from the caller's platform state `previous` with `B + F` initial-key slots). The theorem `lor` proves both directions of `W ≤ ½·E + originLoss + Σ_t lorLoss t true + ½·Σ_t lorLoss t false` and `½·E ≤ W + originLoss + Σ_t lorLoss t true + ½·Σ_t lorLoss t false`, and `advantage_le` bounds the experiment's centered advantage by the same loss.

The proof instantiates the skeleton `InitialPayloadLorSkeleton.lor_of_hops` once: the intermediate games are the slot partition component (`LorSlots.component`), the unfiltered and checked per-slot nonce games (`LorSlotClient.unfiltered`, `LorNonceGap.checked`) and the CTX random endpoint (`LorFairness.ideal`); the losses are the origin family (`LorOrigin.originAdvantage`), the material loss (`LorMaterial.materialLoss`), the nonce recovery loss (`LorNonce.nonceLoss`) and the finite CTX loss `finiteCtxLoss`. Each of the nine hop hypotheses is discharged by its proved theorem at that same instantiation; none is supplied by the caller.

The CTX loss is finite: `finiteCtxLoss` is the full-output CTX loss of `LiveFsCtxPrivacy.loss` with the one-unit fallback outside the 96-bit seal-counter range, so no infinite residual appears in any exported loss (`finiteCtxLoss_ne_top`). Its hop `finite_ctx_hop` derives the hash, seal and raw-opening allowances internally from the attacker's public budget, exactly as `LorSlotCtx.ctx_hop` does. `lor_with_resources` adds the full-output validation resource certificate of every per-slot decision client; it transports the slot certificate of `LorSlotResources`, stated at the raw capacity reservation, to the endpoint's allocation leaf with lane B's existing allocation configuration premise. No cryptographic assumption beyond those of the hop losses is made, and no whole-execution, whole-method or secrecy equality is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)

variable {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)
variable (guess : RegistrationNativeExperiment.Public → A → Bool)
variable (budget : Budget) (previous : P) (placeholder : ratchet.RatchetMaterial)
variable (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
variable (qGenerate qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (candidate : PqxdhKemIndCca.MlKemSharedSecret)
variable (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
  bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ publicKey,
  (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps publicKey)).IsTotalQueryBound qEncap)
variable (registrationBound : ∀ before, (configuration.reserveRegistration.run before).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ before, (configuration.reservePeer.run before).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount before, ((configuration.reserveFrame amount).run before).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount before, ((configuration.reservePackets amount).run before).IsTotalQueryBound caps.packet)

local notation "cap" => budget.cap 4 + budget.cap 5
local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "alloc" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "EV" => RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) guess budget
local notation "CHECKED" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked setup checks wire route source
  (pure true) identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
  configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds
local notation "DECISION" => RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision setup checks wire route source
  (pure true) identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
  configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds

/-- The intermediate games of the skeleton at the endpoint configuration: the slot partition component of the hidden game, the unfiltered and checked per-slot nonce games and the CTX random endpoint of the per-slot decision client. -/
noncomputable def games : RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.Games A budget where
  component bit t event o :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.component setup checks wire route source (pure true)
      identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
      configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds bit adversary
      previous budget t event o
  unfiltered bit t event s :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.unfiltered setup checks wire route source (pure true)
      identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
      configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds bit adversary
      previous budget t s event
  checked bit t event s := CHECKED bit adversary previous budget t s event
  ideal bit t event s :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.ideal setup checks wire route source (pure true)
      identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
      configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds adversary
      previous budget bit t event s

/-- The finite full-output CTX loss of the per-slot decision client at experiment bit `bit`, target `t`, slot `s` and event side `w`: the five concrete full-output CTX terms with the conservative startup hash allowance and the Build-plus-Finish seal and raw allowances, and the finite value 1 outside the 96-bit seal-counter range. -/
noncomputable def finiteCtxLoss (bit : Bool) (t : Target budget) (s : Slot budget) (w : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
    setup.source.crypto fallback (DECISION bit adversary previous budget t s guess w)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceHashBudget.envelope budget + 1) cap cap

/-- The named losses of the skeleton at the endpoint configuration. -/
noncomputable def losses : RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.Losses budget where
  origin bit := RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.originAdvantage configuration identityIndex
    serverKeyId bounds adversary budget previous edFallback ordinaryFallback bit
  material bit t w := RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.materialLoss configuration identityIndex
    serverKeyId bounds adversary guess budget previous bit t w
  nonce bit t _ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonceLoss setup checks wire route source
    (pure true) identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
    configuration.reservePeer configuration.reserveFrame configuration.erased helper writer bounds bit adversary previous budget t
  ctx bit t s w := finiteCtxLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback
    bit t s w

/-- The changed-prekey origin loss, averaged over the experiment bit and charged once. -/
noncomputable def originLoss : ℝ≥0∞ :=
  2⁻¹ * ∑ bit : Bool, RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.originAdvantage configuration identityIndex
    serverKeyId bounds adversary budget previous edFallback ordinaryFallback bit

/-- The per-target loss at event side `w`, averaged over the experiment bit: the material loss plus, for each initial-key slot, the finite CTX loss and the nonce recovery loss. -/
noncomputable def lorLoss (t : Target budget) (w : Bool) : ℝ≥0∞ :=
  2⁻¹ * ∑ bit : Bool,
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.materialLoss configuration identityIndex serverKeyId bounds
        adversary guess budget previous bit t w +
      ∑ s : Slot budget,
        (finiteCtxLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback bit t s w +
          RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonceLoss setup checks wire route source (pure true)
            identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
            configuration.reservePeer configuration.reserveFrame configuration.erased helper writer bounds bit adversary previous
            budget t))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- The finite CTX loss is never infinite. -/
theorem finiteCtxLoss_ne_top : ∀ bit t s w,
    finiteCtxLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback bit t s w ≠ ⊤ :=
  fun _ _ _ _ => RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss_ne_top _ _ _ _ _ _ _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- The finite CTX loss never exceeds the earlier per-slot CTX loss `LorSlotCtx.ctxLoss` (which is `⊤` outside the 96-bit seal-counter range): both agree inside the range, and outside it the finite loss is 1. -/
theorem finiteCtxLoss_le_ctxLoss : ∀ bit t s w,
    finiteCtxLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback bit t s w ≤
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctxLoss setup checks wire route source (pure true) identityIndex
        serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration configuration.reservePeer
        configuration.reserveFrame configuration.erased helper writer placeholder bounds bit adversary previous budget t s fallback
        guess w := by
  intro bit t s w
  unfold finiteCtxLoss RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctxLoss
  split
  · exact le_rfl
  · exact le_top

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
include bounded generation signing in
/-- CTX hop with the finite loss: the checked per-slot source game of the actual decision client is within `finiteCtxLoss` of its full-output random view. The hash, seal and raw-opening allowances are derived internally from the public budget (`LorSlotCtxBounds.hashes`, `seals`, `raw`). -/
theorem finite_ctx_hop : ∀ bit t w s,
    ENNReal.ofReal ((CHECKED bit adversary previous budget t s (EV t w bit)).boolDistance
      (AdaptiveCtxPrivacyGuard.randomView RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode
        (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto (DECISION bit adversary previous budget t s guess w)))) ≤
      finiteCtxLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback bit t s w := by
  intro bit t w s
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_decision]
  apply RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.privacy
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes setup checks wire route source (pure true)
        identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
        configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds bit adversary
        previous budget t s bounded qGenerate qSign generation signing
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals setup checks wire route source (pure true)
        identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
        configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds bit adversary
        previous budget t s bounded
  · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.decision, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw setup checks wire route source (pure true)
        identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
        configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds bit adversary
        previous budget t s bounded

include objects bounded generation signing correct functional candidate shortRejects in
/-- The initial-payload left-or-right bound of the actual public adapter, in both directions, with every skeleton hop discharged at one instantiation. -/
theorem lor :
    (𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := cap) configuration identityIndex
        serverKeyId rng adversary guess).run' previous] {true} ≤
      2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := cap) configuration identityIndex
        serverKeyId rng adversary).run' previous] {true} +
        originLoss configuration identityIndex serverKeyId bounds adversary budget previous edFallback ordinaryFallback +
        (∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t true) +
        2⁻¹ * ∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t false) ∧
    (2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := cap) configuration identityIndex
        serverKeyId rng adversary).run' previous] {true} ≤
      𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := cap) configuration identityIndex
        serverKeyId rng adversary guess).run' previous] {true} +
        originLoss configuration identityIndex serverKeyId bounds adversary budget previous edFallback ordinaryFallback +
        (∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t true) +
        2⁻¹ * ∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t false) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.lor_of_hops configuration objects identityIndex serverKeyId rng
    bounds adversary guess budget previous
    (games configuration identityIndex serverKeyId bounds adversary budget previous placeholder)
    (losses configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback edFallback
      ordinaryFallback)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.origin_hop configuration identityIndex serverKeyId bounds
      adversary budget previous edFallback ordinaryFallback shortRejects bounded)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.cover_hop configuration identityIndex serverKeyId bounds
      adversary guess budget previous bounded)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.material_hop configuration identityIndex serverKeyId bounds
      adversary guess budget previous correct functional candidate bounded)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.partition_hop setup checks wire route source (pure true)
      identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
      configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds adversary guess
      previous budget configuration.converted configuration.sealLength)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.slot_source_hop setup checks wire route source (pure true)
      identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
      configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds adversary guess
      previous budget configuration.converted configuration.sealLength)
    (fun bit t w s => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonce_bound_decision setup checks wire route
      source (pure true) identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc
      configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased helper writer
      placeholder bounds bit adversary previous budget t s bounded configuration.converted configuration.sealLength guess w)
    (finite_ctx_hop configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder bounded qGenerate qSign
      fallback generation signing)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_some setup checks wire route source (pure true)
      identityIndex serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration
      configuration.reservePeer configuration.reserveFrame configuration.erased helper writer placeholder bounds adversary previous
      budget guess)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_none setup checks source (pure true) identityIndex
      serverKeyId configuration.keyView configuration.sealFailure alloc configuration.reserveRegistration configuration.reservePeer
      configuration.reserveFrame configuration.erased helper configuration.reservePackets placeholder bounds adversary previous
      budget configuration.converted configuration.sealLength bounded guess)


include objects bounded generation signing correct functional candidate shortRejects in
/-- The centered advantage of the actual initial-payload experiment is bounded by the origin loss plus the per-target losses (winning side with weight one, eligibility side with weight one half). -/
theorem advantage_le :
    RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.advantage (n := cap) configuration identityIndex serverKeyId rng
        adversary guess previous ≤
      originLoss configuration identityIndex serverKeyId bounds adversary budget previous edFallback ordinaryFallback +
        (∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t true) +
        2⁻¹ * ∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t false := by
  have both := lor configuration objects identityIndex serverKeyId rng bounds adversary guess budget previous placeholder bounded qGenerate qSign
    fallback edFallback ordinaryFallback generation signing correct functional candidate shortRejects
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.advantage
  apply RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute_of_games
  · simpa only [add_assoc] using both.1
  · simpa only [add_assoc] using both.2

include objects allocation bounded generation signing correct functional candidate shortRejects keygenBound encapBound
  registrationBound peerBound bytesBound packetsBound in
/-- The left-or-right bound together with the full-output validation resource certificate of every per-slot decision client whose CTX loss enters `lorLoss`: the hash allowance is the public envelope plus one, seals and raw openings are bounded by `B + F`, and the uniform and plaintext bills are the slot bills of `LorSlotResources`. The certificate of `LorSlotResources.slot_resources`, stated at the raw capacity reservation, is transported to the endpoint's allocation leaf with lane B's existing allocation configuration premise. -/
theorem lor_with_resources :
    (((𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := cap) configuration identityIndex
        serverKeyId rng adversary guess).run' previous] {true} ≤
      2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := cap) configuration identityIndex
        serverKeyId rng adversary).run' previous] {true} +
        originLoss configuration identityIndex serverKeyId bounds adversary budget previous edFallback ordinaryFallback +
        (∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t true) +
        2⁻¹ * ∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t false) ∧
    (2⁻¹ * 𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.eligibleGame (n := cap) configuration identityIndex
        serverKeyId rng adversary).run' previous] {true} ≤
      𝒟[(RegistrationNativePlatformPublicAdapterInitialPayloadExperiment.guessingGame (n := cap) configuration identityIndex
        serverKeyId rng adversary guess).run' previous] {true} +
        originLoss configuration identityIndex serverKeyId bounds adversary budget previous edFallback ordinaryFallback +
        (∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t true) +
        2⁻¹ * ∑ t, lorLoss configuration identityIndex serverKeyId bounds adversary guess budget previous placeholder fallback t false)) ∧
    ∀ bit t s w, RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.Resources setup.source.crypto
      (DECISION bit adversary previous budget t s guess w) bounds budget caps 0 qGenerate qSign qKeygen qEncap 0) := by
  refine ⟨lor configuration objects identityIndex serverKeyId rng bounds adversary guess budget previous placeholder bounded qGenerate qSign
    fallback edFallback ordinaryFallback generation signing correct functional candidate shortRejects, fun bit t s w => ?_⟩
  have same : alloc = RegistrationNativePlatformConcreteSource.rawAllocation configuration.reserveFrame := by
    funext before capacity
    simp only [RegistrationNativePlatformExtractedSdkBuildNormal.allocation, RegistrationNativePlatformConcreteSource.rawAllocation,
      allocation before capacity]
  rw [same]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.slot_resources setup checks wire route source
    (pure true) identityIndex serverKeyId configuration.keyView configuration.sealFailure configuration.reserveRegistration
    configuration.reservePeer configuration.reserveFrame configuration.reservePackets configuration.erased placeholder bounds bit
    adversary previous budget t s
    (RegistrationNativeKemSourceBills.functionalCaps setup functional qKeygen qEncap keygenBound encapBound) qGenerate qSign
    generation signing caps registrationBound peerBound bytesBound packetsBound 0
    (by rw [StateT.run_pure]; trivial) bounded guess w

#guard_full_output_values lor includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.lor_of_hops,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorOrigin.origin_hop,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.cover_hop,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorMaterial.material_hop,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.partition_hop,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlots.slot_source_hop,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonce.nonce_bound_decision,
  finite_ctx_hop,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_some,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorFairness.fair_none]
#guard_full_output_values finite_ctx_hop includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceGap.checked_decision,
  RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.privacy,
  AdaptiveCtxFullOutputValidation.validationReduction,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.hashes,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.seals,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtxBounds.raw]
#guard_full_output_values lor excludes [
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctxLoss,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotCtx.ctx_hop]
#guard_full_output_values advantage_le includes [lor, RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute_of_games]
#guard_full_output_values lor_with_resources includes [lor,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResources.slot_resources,
  RegistrationNativeKemSourceBills.functionalCaps]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.games' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.games

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finiteCtxLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finiteCtxLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.losses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.losses

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.originLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.originLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.lorLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.lorLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finiteCtxLoss_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finiteCtxLoss_ne_top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finite_ctx_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finite_ctx_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.advantage_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.advantage_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.lor_with_resources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finiteCtxLoss_le_ctxLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSecurity.finiteCtxLoss_le_ctxLoss
