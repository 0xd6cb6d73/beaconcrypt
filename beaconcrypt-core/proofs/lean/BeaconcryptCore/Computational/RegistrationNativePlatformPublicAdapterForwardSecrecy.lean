-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources
/-! The record forward-secrecy endpoint combines the accepted root hop, private root partition, initialization, lineage and full-output CTX hops with exact ideal fairness. The session root loss is paid once, and the remaining losses are summed over the private root index. The resource endpoint adds the original five resource clauses and the exact bridge to the live-disclosure profile; cost premises do not enter the security theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session Direction LiveRespects depthBound)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (previous : P)
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)

/-- The accepted actual record game, with exactly its original interface and optional startup. -/
noncomputable abbrev recordGame := @RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame

/-- Every indexed telescope field is supplied by its accepted concrete hop or exact partition. -/
noncomputable def telescope (qRead : Nat)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication)) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope
      (Session budget) (Fin (budget.accept + budget.finish)) (depthBound budget)
      (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.shareGame (n := n) configuration correct.root objects ensureInit serverEd
        identityIndex identifier rng bounds adversary budget filter guess previous) where
  root := RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootUniform (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  rootPart := RegistrationNativePlatformPublicAdapterLiveFsRootSplit.rootPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  initialPart := RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialPart (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  atDepth := RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  above := RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  ideal := fun session index direction depth winning => RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ideal (n := n) configuration session identityIndex identifier rng previous bounds adversary index direction depth filter guess winning
  rootLoss := RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  initialLoss := fun session index winning => RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous session index winning qRead
  lineLoss := fun session index direction stage winning => RegistrationNativePlatformPublicAdapterLiveFsLineageHop.lineLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous session index direction stage winning qRead
  ctxLoss := fun session index direction depth winning => RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss (n := n) configuration session identityIndex identifier rng previous bounds adversary index direction depth filter guess winning fallback qRead
  rootHop := RegistrationNativePlatformPublicAdapterLiveFsRootDistance.root_distance (n := n) configuration objects ensureInit serverEd identityIndex identifier rng correct.root bounds adversary budget filter guess previous functional qRead bounded
  rootSplit := RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_split (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous qRead bounded
  initialHop := fun session index winning => RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initial_hop (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous session index winning qRead correct bounded
  recordSplit := RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.record_split (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  aboveSplit := RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above_split (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous
  lineHop := fun session index direction stage winning => RegistrationNativePlatformPublicAdapterLiveFsLineageHop.line_hop (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous session index direction stage winning qRead correct bounded
  ctxHop := fun session index direction depth winning => RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctx_hop (n := n) configuration session identityIndex identifier rng previous bounds adversary index direction depth filter guess winning (views := configuration.views) objects ensureInit serverEd fallback qRead bounded
  fair := fun session index direction depth => RegistrationNativePlatformPublicAdapterLiveFsFairness.fair (n := n) configuration session identityIndex identifier rng previous bounds adversary index direction depth filter guess

variable (qRead : Nat) (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
variable (bounded : ∀ publication, LiveRespects .P budget qRead (adversary publication))

/-- One root loss per session, followed by the private-index initialization, lineage and CTX sums. -/
noncomputable def targetLoss (session : Session budget) (winning : Bool) : ENNReal :=
  (telescope (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded).sessionLoss session winning

/-- The literal loss has no separate alias or stop summand; those costs are already in the CTX hop. -/
theorem targetLoss_eq (session : Session budget) (winning : Bool) :
    targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session winning =
      RegistrationNativePlatformPublicAdapterLiveFsRootDistance.rootLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous session winning +
      (∑ index : Fin (budget.accept + budget.finish), RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initialLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous session index winning qRead) +
      (∑ index : Fin (budget.accept + budget.finish), ∑ direction, ∑ stage ∈ Finset.range (depthBound budget - 1), RegistrationNativePlatformPublicAdapterLiveFsLineageHop.lineLoss (n := n) configuration identityIndex identifier rng bounds adversary budget filter guess previous session index direction stage winning qRead) +
      ∑ index : Fin (budget.accept + budget.finish), ∑ direction, ∑ depth ∈ Finset.range (depthBound budget), RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctxLoss (n := n) configuration session identityIndex identifier rng previous bounds adversary index direction depth filter guess winning fallback qRead := rfl

/-- Both centered record secrecy inequalities follow from the concrete indexed telescope and the original session split. -/
theorem record_lor :
    (𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous false] {true} +
        (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session true) + 2⁻¹ * (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session false)) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous false] {true} ≤
      𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous true] {true} +
        (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session true) + 2⁻¹ * (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session false)) := by
  exact RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.lor_of_telescope
    (telescope (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded)
    (RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_split (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous)

variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qGenerate qSign qKeygen qEncap : Nat)
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation generation signing keygenBound encapBound registrationBound peerBound bytesBound packetsBound

/-- The same security bound, all five original resource clauses including generation, and the original live-disclosure observation identity. -/
theorem record_lor_with_resources :
  ((𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous true] {true} ≤
      2⁻¹ * 𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous false] {true} +
        (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session true) + 2⁻¹ * (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session false)) ∧
    (2⁻¹ * 𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous false] {true} ≤
      𝒟[recordGame (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous true] {true} +
        (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session true) + 2⁻¹ * (∑ session, targetLoss (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded session false))) ∧
  (∀ (session : Session budget) (winning : Bool),
    RegistrationNativePlatformPublicAdapterLiveFsResources.Resources (n := n) configuration bounds adversary budget filter guess identityIndex identifier rng previous
      qRead qGenerate qSign qKeygen qEncap caps session winning) ∧
  (∀ decision : RegistrationNativeExperiment.Public → Value × RegistrationNativeLedger.State →
      RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n KemSK R P source) → Bool,
    RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) configuration identityIndex identifier rng bounds .P adversary
      (fun publication output => match output.1 with
        | .ok (value, returned) => decision publication value (RegistrationNativePlatformPublicAdapterSourceRuntime.join returned output.2)
        | .fail _ | .div => false) =
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordExecution.profile (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds .P adversary
      (fun created credential publication result => decision publication (result.1, result.2.1)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.physical configuration created credential result.2))) := by
  refine ⟨record_lor (n := n) configuration objects ensureInit serverEd identityIndex identifier rng bounds adversary budget filter guess previous fallback qRead functional correct bounded, ?_, ?_⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsResources.resources (n := n) configuration bounds adversary budget filter guess identityIndex identifier rng previous caps allocation qGenerate qSign qKeygen qEncap generation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound qRead bounded
  · exact RegistrationNativePlatformPublicAdapterLiveFsSkeleton.observe_profile (n := n) configuration correct.root objects ensureInit serverEd identityIndex identifier rng bounds adversary

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.recordGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.recordGame
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.recordGame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.recordGame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.telescope
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.telescope includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootDistance.root_distance,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootSplit.root_split,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCell.initial_hop,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.record_split,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.above_split,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageHop.line_hop,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxHop.ctx_hop,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsFairness.fair]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.telescope,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope.sessionLoss]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss_eq
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss_eq includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.targetLoss]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.lor_of_telescope,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.telescope,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.record_split]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsResources.resources,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton.observe_profile,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile]
