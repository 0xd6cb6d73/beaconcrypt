-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp

/-! The actual initialized public-adapter archival LR endpoint. Coverage charges the original signature-origin loss once. Prefix, entry key-schedule and full-output record reductions are summed once per canonical target, at weight one for winning and one half for eligibility. The accepted known-to-hidden step is exact and adds no loss. The original adaptive archival post, source failures and persistent platform state are retained. The resource sibling exposes the complete original record, validation, post, prefix and entry certificate. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEvents (lift)
variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (qGenerate qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (postCaps : Fin 3 → Nat) (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "worldWork" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap)
  configuration bounds first second budget previous (pure true) identityIndex serverKeyId
local notation "fullBill" => RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill budget bounds qGenerate qKeygen
  caps.packet caps.registration qEncap caps.peer qSign caps.bytes postCaps
local notation "originTerm" => RegistrationNativePlatformPublicAdapterFullOutputSecurity.originLoss configuration identityIndex
  serverKeyId bounds first budget previous edFallback ordinaryFallback

/-- The actual archival LR event, including its original post client. -/
noncomputable def lorBroad (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad configuration identityIndex serverKeyId rng bounds
    first second budget previous filter guess winning

/-- A canonical target share of the same actual archival LR event. -/
noncomputable def lorShare (target : Target budget) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorShare configuration identityIndex serverKeyId rng bounds
    first second budget previous filter guess target winning

/-- The original startup-averaged prefix reduction loss. -/
noncomputable def prefixLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss configuration identityIndex serverKeyId bounds
    first second budget previous filter guess target winning

/-- The original startup-averaged entry key-schedule loss. -/
noncomputable def keyLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss configuration identityIndex serverKeyId bounds
    first second budget previous filter guess target winning

/-- Chain-key, full-output CTX integrity and CTX privacy reductions for the actual hidden World client. -/
noncomputable def recordLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.recordLoss setup serverKeyId budget codecD routeD fallback
    worldWork fullBill filter guess target winning

/-- The three per-target losses; the exact known-to-hidden step adds no term. -/
noncomputable def lorLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  prefixLoss configuration identityIndex serverKeyId bounds first second budget previous filter guess target winning +
  keyLoss configuration identityIndex serverKeyId bounds first second budget previous filter guess target winning +
  recordLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps
    postCaps fallback filter guess target winning

/-- The complete original Bills certificate for the actual LR record observer and corresponding prefix decision. -/
def Resources (target : Target budget) (winning : Bool) : Prop :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Resources (n := cap)
    (configuration := configuration) (caps := caps) (qKeygen := qKeygen) (qEncap := qEncap) (qSign := qSign)
    (qGenerate := qGenerate) (bounds := bounds) (budget := budget) (first := first) (second := second)
    (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId) (postCaps := postCaps)
    (codec := codecD) (route := routeD)
    (observe := Bool.rec
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target false)
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target true) winning)
    (decision := lift (Bool.rec
      (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target false)
      (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target true) winning))
    (target := target)

variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
variable (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
variable (postBounded : ∀ publication reply reveal,
  RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (second publication reply reveal))
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (registrationBound : ∀ before, (configuration.reserveRegistration.run before).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ before, (configuration.reservePeer.run before).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount before, ((configuration.reserveFrame amount).run before).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount before, ((configuration.reservePackets amount).run before).IsTotalQueryBound caps.packet)
variable (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
  bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)


include objects allocation bounded postBounded generation signing keygenBound encapBound registrationBound peerBound bytesBound packetsBound correct functional shortRejects in
/-- Both centered directions for the actual archival LR event, with one origin term and the exact per-target prefix, key-stage and record losses. -/
theorem lor :
    (𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess true] {true} ≤
      2⁻¹ * 𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess false] {true} + originTerm +
      (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target true) +
      2⁻¹ * (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target false)) ∧
    (2⁻¹ * 𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess false] {true} ≤
      𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess true] {true} + originTerm +
      (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target true) +
      2⁻¹ * (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target false)) := by
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.lor_of_hops
    setup serverKeyId bounds budget codecD routeD fallback worldWork fullBill configuration identityIndex rng
    first second previous edFallback ordinaryFallback filter guess
    (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid configuration identityIndex serverKeyId bounds first second
      budget previous filter guess)
    (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss configuration identityIndex serverKeyId bounds first second
      budget previous filter guess)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss configuration identityIndex serverKeyId bounds first second
      budget previous filter guess)
    correct
    (RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.cover_hyp configuration objects allocation identityIndex serverKeyId rng
      bounds first second budget bounded previous edFallback ordinaryFallback shortRejects filter guess)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.mass_hyp configuration objects allocation identityIndex serverKeyId rng
      bounds first second budget previous filter guess)
    (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.prefixHyp configuration identityIndex serverKeyId rng bounds
      first second budget previous objects correct functional bounded filter guess)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hyp configuration identityIndex serverKeyId bounds first second
      budget previous filter guess correct bounded)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureBills.record_hyp (n := cap) (configuration := configuration)
      (allocation := allocation) (qKeygen := qKeygen) (qPacket := caps.packet) (qRegistration := caps.registration)
      (qEncap := qEncap) (qPeer := caps.peer) (qSign := qSign) (qBytes := caps.bytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := signing) (encapBound := encapBound) (registrationBound := registrationBound)
      (peerBound := peerBound) (bytesBound := bytesBound) (functional := functional) (bounds := bounds) (budget := budget)
      (first := first) (second := second) (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
      (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps) (bounded := bounded) (postBounded := postBounded)
      codecD routeD)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.fair_hyp (n := cap) configuration bounds first second budget previous
      (pure true) identityIndex serverKeyId routeD filter guess)

section ResourceEndpoint
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Resources

include objects allocation bounded postBounded generation signing keygenBound encapBound registrationBound peerBound bytesBound packetsBound correct functional shortRejects in
/-- The same actual archival LR bound together with all nine original Bills resource fields, for every canonical target and either event bit. -/
theorem lor_with_resources :
    ((𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess true] {true} ≤
      2⁻¹ * 𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess false] {true} + originTerm +
      (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target true) +
      2⁻¹ * (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target false)) ∧
    (2⁻¹ * 𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess false] {true} ≤
      𝒟[lorBroad configuration identityIndex serverKeyId rng bounds first second budget previous filter guess true] {true} + originTerm +
      (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target true) +
      2⁻¹ * (∑ target : Target budget, lorLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback filter guess target false))) ∧
    ∀ (target : Target budget) (winning : Bool), Resources configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps filter guess target winning := by
  exact ⟨lor (configuration := configuration) (identityIndex := identityIndex) (serverKeyId := serverKeyId) (rng := rng)
    (bounds := bounds) (first := first) (second := second) (budget := budget) (previous := previous)
    (qGenerate := qGenerate) (qSign := qSign) (qKeygen := qKeygen) (qEncap := qEncap) (caps := caps)
    (postCaps := postCaps) (fallback := fallback) (edFallback := edFallback) (ordinaryFallback := ordinaryFallback)
    (filter := filter) (guess := guess) (objects := objects) (allocation := allocation) (bounded := bounded)
    (postBounded := postBounded) (generation := generation) (signing := signing) (keygenBound := keygenBound)
    (encapBound := encapBound) (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
    (packetsBound := packetsBound) (correct := correct) (functional := functional) (shortRejects := shortRejects),
    fun target winning => by
      simpa only [Resources] using
        (RegistrationNativePlatformPublicAdapterLaterDisclosureBills.resources (n := cap)
      (configuration := configuration) (allocation := allocation) (caps := caps) (qKeygen := qKeygen) (qEncap := qEncap)
      (qSign := qSign) (qGenerate := qGenerate) (keygenBound := keygenBound) (encapBound := encapBound)
      (generation := generation) (signing := signing) (registrationBound := registrationBound) (peerBound := peerBound)
      (bytesBound := bytesBound) (packetsBound := packetsBound) (functional := functional) (bounds := bounds) (budget := budget)
      (first := first) (second := second) (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
      (postCaps := postCaps) (bounded := bounded) (postBounded := postBounded) (codec := codecD) (route := routeD)
      (observe := Bool.rec
        (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target false)
        (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target true) winning)
      (decision := lift (Bool.rec
        (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target false)
        (RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess target true) winning))
      (target := target))⟩

end ResourceEndpoint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorBroad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorBroad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorShare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorShare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.prefixLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.prefixLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.keyLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.keyLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.recordLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.recordLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.Resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.Resources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor_with_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.lor_of_hops,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.cover_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.mass_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.prefixHyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.record_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation.fair_hyp]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor_with_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.resources]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.lorLoss includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.prefixLoss,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.keyLoss,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.recordLoss]

/-! The APP corollary uses the accepted one-sided middle hop and original claimed-message fresh-byte baseline, with the same actual archival execution and complete resource certificate. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure
open AdapterPublicWrapperRequestMonad
variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalCrypto : CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalLocal : LocalOperations (AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (qGenerate qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (postCaps : Fin 3 → Nat) (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "worldWork" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap)
  configuration bounds first second budget previous (pure true) identityIndex serverKeyId
local notation "fullBill" => RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill budget bounds qGenerate qKeygen
  caps.packet caps.registration qEncap caps.peer qSign caps.bytes postCaps
local notation "originTerm" => RegistrationNativePlatformPublicAdapterFullOutputSecurity.originLoss configuration identityIndex
  serverKeyId bounds first budget previous edFallback ordinaryFallback

local notation "base256" => ((256 ^ bounds.min : Nat) : ℝ≥0∞)⁻¹

/-- The actual archival claimed fresh-message event, including its original post client. -/
noncomputable def appBroad : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appBroad configuration identityIndex serverKeyId rng bounds
    first second budget previous claim

/-- The winning or selector share at one canonical target of the actual archival APP event. -/
noncomputable def appShare (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.appShare configuration identityIndex serverKeyId rng bounds
    first second budget previous claim target winning

/-- Prefix, APP entry key-schedule and full-output record losses, with no hidden-recovery term. -/
noncomputable def appLoss (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) (winning : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss configuration identityIndex serverKeyId bounds
    first second budget previous claim target winning +
  RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss configuration identityIndex serverKeyId bounds
    first second budget previous claim target winning +
  RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss setup serverKeyId budget codecD routeD fallback
    worldWork fullBill claim target winning

/-- The complete original Bills certificate at the actual APP record observer and paired canonical native decision. -/
def AppResources (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) (winning : Bool) : Prop :=
  RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Resources (n := cap)
    (configuration := configuration) (caps := caps) (qKeygen := qKeygen) (qEncap := qEncap) (qSign := qSign)
    (qGenerate := qGenerate) (bounds := bounds) (budget := budget) (first := first) (second := second)
    (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId) (postCaps := postCaps)
    (codec := codecD) (route := routeD)
    (observe := Bool.rec
      (RegistrationNativeWeightedRecordView.selection setup.source.crypto canonical serverKeyId budget claim target)
      (RegistrationNativeWeightedRecordView.winning setup.source.crypto canonical serverKeyId budget claim target) winning)
    (decision := RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift (Bool.rec
      (fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)
      (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target) winning))
    (target := target)
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (allocation : ∀ before capacity, configuration.allocateJoin before capacity = configuration.reserveFrame capacity.val)
variable (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
variable (postBounded : ∀ publication reply reveal,
  RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (second publication reply reveal))
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (registrationBound : ∀ before, (configuration.reserveRegistration.run before).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ before, (configuration.reservePeer.run before).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount before, ((configuration.reserveFrame amount).run before).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount before, ((configuration.reservePackets amount).run before).IsTotalQueryBound caps.packet)
variable (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (shortRejects : ∀ (publicKey : PqxdhEd25519EufCma.Ed25519PublicKey) bytes,
  bytes.length < 64 → setup.source.crypto.verify publicKey.toList bytes = none)



include objects allocation bounded postBounded generation signing keygenBound encapBound registrationBound peerBound bytesBound packetsBound correct functional shortRejects in
/-- The actual archival APP success probability is bounded by the original origin loss, one fresh-byte baseline and per-target prefix, key-stage and record losses. -/
theorem app_weighted :
    𝒟[appBroad configuration identityIndex serverKeyId rng bounds first second budget previous claim] {true} ≤ originTerm + base256 +
      (∑ target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget, appLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback claim target true) +
      base256 * (∑ target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget, appLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback claim target false) := by
  exact RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_of_hops'
    setup serverKeyId bounds budget codecD routeD fallback worldWork fullBill configuration identityIndex rng
    first second previous edFallback ordinaryFallback claim
    (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appMid configuration identityIndex serverKeyId bounds first second
      budget previous claim)
    (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss configuration identityIndex serverKeyId bounds first second
      budget previous claim)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss configuration identityIndex serverKeyId bounds first second
      budget previous claim)
    correct
    (RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_cover_hyp configuration objects allocation identityIndex serverKeyId rng
      bounds first second budget bounded previous edFallback ordinaryFallback shortRejects claim)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_mass_hyp configuration identityIndex serverKeyId rng
      bounds first second budget previous claim)
    (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.appPrefixHyp configuration identityIndex serverKeyId rng bounds
      first second budget previous objects correct functional bounded claim)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_middle_hyp' configuration identityIndex serverKeyId bounds first second
      budget previous claim correct bounded)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureBills.record_hyp (n := cap) (configuration := configuration)
      (allocation := allocation) (qKeygen := qKeygen) (qPacket := caps.packet) (qRegistration := caps.registration)
      (qEncap := qEncap) (qPeer := caps.peer) (qSign := qSign) (qBytes := caps.bytes) (keygenBound := keygenBound)
      (packetsBound := packetsBound) (originalSigning := signing) (encapBound := encapBound) (registrationBound := registrationBound)
      (peerBound := peerBound) (bytesBound := bytesBound) (functional := functional) (bounds := bounds) (budget := budget)
      (first := first) (second := second) (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
      (qGenerate := qGenerate) (generation := generation) (postCaps := postCaps) (bounded := bounded) (postBounded := postBounded)
      codecD routeD)
    (RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp.app_fresh_hyp (n := cap) configuration bounds first second budget previous
      (pure true) identityIndex serverKeyId routeD claim)

section AppResourceEndpoint
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureBills.Resources

include objects allocation bounded postBounded generation signing keygenBound encapBound registrationBound peerBound bytesBound packetsBound correct functional shortRejects in
/-- The actual archival APP bound and all nine original Bills resource fields, for every target and either winning/selector bit. -/
theorem app_weighted_with_resources :
    (𝒟[appBroad configuration identityIndex serverKeyId rng bounds first second budget previous claim] {true} ≤ originTerm + base256 +
      (∑ target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget, appLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback claim target true) +
      base256 * (∑ target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget, appLoss configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps fallback claim target false)) ∧
    ∀ (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) (winning : Bool), AppResources configuration identityIndex serverKeyId bounds first second budget previous qGenerate qSign qKeygen qEncap caps postCaps claim target winning := by
  exact ⟨app_weighted (configuration := configuration) (identityIndex := identityIndex) (serverKeyId := serverKeyId) (rng := rng)
    (bounds := bounds) (first := first) (second := second) (budget := budget) (previous := previous)
    (qGenerate := qGenerate) (qSign := qSign) (qKeygen := qKeygen) (qEncap := qEncap) (caps := caps)
    (postCaps := postCaps) (fallback := fallback) (edFallback := edFallback) (ordinaryFallback := ordinaryFallback)
    (claim := claim) (objects := objects) (allocation := allocation) (bounded := bounded)
    (postBounded := postBounded) (generation := generation) (signing := signing) (keygenBound := keygenBound)
    (encapBound := encapBound) (registrationBound := registrationBound) (peerBound := peerBound) (bytesBound := bytesBound)
    (packetsBound := packetsBound) (correct := correct) (functional := functional) (shortRejects := shortRejects),
    fun target winning => by
      simpa only [AppResources] using
        (RegistrationNativePlatformPublicAdapterLaterDisclosureBills.resources (n := cap)
          (configuration := configuration) (allocation := allocation) (caps := caps) (qKeygen := qKeygen) (qEncap := qEncap)
          (qSign := qSign) (qGenerate := qGenerate) (keygenBound := keygenBound) (encapBound := encapBound)
          (generation := generation) (signing := signing) (registrationBound := registrationBound) (peerBound := peerBound)
          (bytesBound := bytesBound) (packetsBound := packetsBound) (functional := functional) (bounds := bounds) (budget := budget)
          (first := first) (second := second) (previous := previous) (identityIndex := identityIndex) (serverKeyId := serverKeyId)
          (postCaps := postCaps) (bounded := bounded) (postBounded := postBounded) (codec := codecD) (route := routeD)
          (observe := Bool.rec
            (RegistrationNativeWeightedRecordView.selection setup.source.crypto canonical serverKeyId budget claim target)
            (RegistrationNativeWeightedRecordView.winning setup.source.crypto canonical serverKeyId budget claim target) winning)
          (decision := RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lift (Bool.rec
            (fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
              result.1 result.2)
            (RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target) winning))
          (target := target))⟩

end AppResourceEndpoint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appBroad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appBroad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appShare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appShare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.AppResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.AppResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted_with_resources

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_of_hops',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_cover_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureCoverage.app_mass_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefixPackaging.appPrefixHyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_middle_hyp',
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.record_hyp,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp.app_fresh_hyp]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted_with_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.app_weighted,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.resources]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosure.appLoss includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss]
